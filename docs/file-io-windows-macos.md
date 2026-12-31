# File I/O on Windows and macOS

What the API from [file-io.md](file-io.md) needs from Windows and macOS target implementations. **Those
implementations are out of scope for now.** This is written down so that the portable API stays implementable on both.

The rules are the same as on Linux: a `Directory` is a handle, names are resolved once, no `Directory` method follows
a symbolic link, and every operation that takes a path checks and acts in one call. No target implementation may build
a path string from a directory and a `RelativePath` and open that; it reintroduces exactly the races the API is built
to avoid.

## Windows

### Handles and resolving

* A `Directory` is a handle opened with `FILE_FLAG_BACKUP_SEMANTICS`. Everything relative to it goes through
  `NtCreateFile` with `RootDirectory` set to that handle.
* Each component is opened with `FILE_OPEN_REPARSE_POINT`; a reparse point (symbolic link, junction, mounted folder)
  fails with `IsASymbolicLink`.
* The share mode always includes `FILE_SHARE_DELETE` (with read and write). Without it, holding a handle keeps other
  processes from renaming or deleting the object, an effect that a `read` handle must not have and that Linux does
  not have.
* The kind of an opened object comes from the handle (`GetFileInformationByHandleEx`), the target of a symbolic link
  from `FSCTL_GET_REPARSE_POINT` on the handle.
* `identity()` is the volume serial number and the 128-bit file id (`FILE_ID_INFO`).
* `createDirectory` is one `NtCreateFile` with `FILE_CREATE` and `FILE_DIRECTORY_FILE`: creating and opening happen
  in one call, so the gap that `createDirectory` has on Linux does not exist here.
* `deleteFile` and `deleteDirectory` can be done on a handle (`FileDispositionInfo`), so Windows can delete exactly
  the object that was opened.
* `rename` and `moveTo` go through `SetFileInformationByHandle` with `FileRenameInfo`, relative to the directory
  handle; `FailIfExists` leaves out `ReplaceIfExists`. `ERROR_NOT_SAME_DEVICE` becomes `CrossDevice`.
* A `PathComponent` holds WTF-8, converted from and to UTF-16. Windows names are UTF-16 that need not be valid
  (unpaired surrogates), and WTF-8 represents all of them.

### Drive letters and roots

There is no single root. `C:\` and `H:\` are different directories, opened separately through `FileSystem`:

```
system = fs.directory("C:\\")      // read Directory on one volume
home   = fs.directoryMut("H:\\")   // own Directory on another, maybe a network share
```

Nothing in the portable API has a root: a `RelativePath` cannot name a drive, and a `Directory` has no parent or root
operation. So drive letters appear only in the native paths `FileSystem` takes, and no `Directory` reaches another
drive. On Linux `fs.directory("/")` happens to reach everything; on Windows no directory does, and the API never
needs one, as the authority over everything is `FileSystem` itself.

What `FileSystem` accepts:

| path                                 | how                                                                         |
|--------------------------------------|-----------------------------------------------------------------------------|
| `C:\a\b`, `c:/a/b`                   | absolute; drive letters ignore case, `/` is a separator too                 |
| `\\server\share\a`                   | UNC                                                                         |
| `\\?\C:\a`, `\\?\Volume{GUID}\a`     | verbatim; the second reaches volumes without a drive letter                 |
| `a\b`                                | relative to the working directory                                           |
| `\a`                                 | rooted on the drive of the working directory, as the Win32 functions do it |
| `C:a`                                | rejected with `InvalidName`                                                 |

`C:a` is relative to "the current directory of drive C", which is no state of the process: `cmd.exe` keeps it in
hidden `=C:` environment variables.

`roots()` returns the roots from `GetLogicalDriveStringsW`. They are names like the ones from `entries()`: drives come
and go, and a program opens one and handles `NotFound`.

One volume can have several names: `subst X: C:\work`, a mapped drive and a UNC path can all lead to the same files.
`FileIdentity` compares equal for the same object however it was reached, and never across volumes.

### Mounted folders

A volume can be mounted into an NTFS folder (`C:\mnt\usb`). That folder is a reparse point with the same tag as a
junction (`IO_REPARSE_TAG_MOUNT_POINT`), so under the rule that reparse points are not followed, it shows up as a
`SymbolicLink` and a `Directory` does not cross into it. Linux crosses mount points.

That difference is deliberate. Creating a junction needs no privileges, and a junction can point at
`\??\Volume{GUID}\`, which makes it look exactly like a mounted folder; crossing mounted folders would let anybody
who can write to a directory lead its handles to another volume. A mounted volume is opened through `FileSystem`,
by its drive letter or its volume GUID.

### Names

* A `:` in a component opens an alternate data stream (`notes.txt:hidden`), not a file. Linux file names often
  contain colons, so `PathComponent` does not reject them; the Windows target implementation rejects them with
  `InvalidName` when an operation runs.
* The names Win32 reserves (`CON`, `NUL`, `COM1`, ... with or without an extension) and names ending in a dot or a
  space are rejected the same way. `NtCreateFile` would create them, but Explorer and most Win32 tools cannot handle
  them afterwards.
* `RelativePath.parse` also splits on `\`.

## macOS

### Handles and resolving

* A `Directory` is a descriptor opened with `O_RDONLY | O_DIRECTORY | O_CLOEXEC`, and operations are `*at` calls, as
  on Linux.
* Resolving a `RelativePath` uses `O_NOFOLLOW_ANY` (macOS 11 and later), or walks the components with
  `openat(..., O_NOFOLLOW | O_DIRECTORY)`.
* There is no `O_PATH`. `open(path)` opens with `O_RDONLY | O_NONBLOCK | O_NOFOLLOW | O_NOCTTY` and `fstat`s the
  descriptor. A symbolic link makes that fail with `ELOOP`; it is then opened with `O_SYMLINK` instead.
* `FailIfExists` for `rename` and `moveTo` is `renameatx_np` with `RENAME_EXCL`.
* `identity()` is `st_dev` and `st_ino`.
* `sync()` should be `fcntl(fd, F_FULLFSYNC)`: `fsync` on macOS does not make the drive flush its cache.
* A `PathComponent` holds the bytes of the name, which are UTF-8 on APFS and HFS+.
* `createDirectory` is `mkdirat` and `openat`, with the same gap as on Linux.

### Open questions

* **The target of a symbolic link from the handle.** It is not clear that macOS can read the target through an
  `O_SYMLINK` descriptor without looking the name up again. This has to be checked before `SymbolicLink.target()`
  is settled for macOS.
* **Special files.** Without `O_PATH`, `open` has to open a FIFO, socket or device for real before it can tell what
  it is, and opening some devices has effects. Linux and Windows do not have this problem.
* **Names that differ only in normalization or case.** APFS is usually case-insensitive and compares names
  insensitive to Unicode normalization; two different `PathComponent`s can name the same file. That is the same on
  Windows (case) and harmless for the API, as facts come from handles, but `PathComponent` equality must not be taken
  for file identity; `FileIdentity` is that.
