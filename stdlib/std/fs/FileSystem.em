package emerge.std.fs

import emerge.platform.fs.{openDirectory, openDirectoryMut, openWorkingDirectory, openWorkingDirectoryMut, rootPaths}

// The file system of the local OS: the authority over all files the process can reach. Whoever takes it hands down
// the directories the rest of the program needs. Each platform implements it in emerge.platform.fs.
export unique class FileSystem {
    export nothrow constructor {}

    // [path] is a native path; a relative one is resolved against the working directory. Symbolic links in it are
    // followed.
    // @throws FileSystemException NotADirectory if [path] names something other than a directory
    export fn directory(self: read _, path: String) -> read Directory = openDirectory(self, path)

    // like [directory], as `mut`
    export fn directoryMut(self: mut _, path: String) -> own Directory = openDirectoryMut(self, path)

    export fn workingDirectory(self: read _) -> read Directory = openWorkingDirectory(self)

    export fn workingDirectoryMut(self: mut _) -> own Directory = openWorkingDirectoryMut(self)

    // the native paths of the roots of the file system. These are unstable and can change between the return
    // of this function and a call to [directory].
    export fn roots(self: read _) -> own Array<String> = rootPaths(self)
}
