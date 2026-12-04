package emerge.platform

import emerge.std.fs.Directory

// The file system of the local OS: the authority over all files the process can reach. There is one, so there is
// one instance of this class. Whoever takes it hands down the directories the rest of the program needs.
export unique class FileSystem {
    export nothrow constructor {}

    // [path] is a native path; a relative one is resolved against the working directory. Symbolic links in it are
    // followed: whoever wrote it means what the OS makes of it.
    // @throws FileSystemException NotADirectory if [path] names something other than a directory
    export intrinsic fn directory(self: read _, path: String) -> read Directory

    // like [directory], as `mut`
    export intrinsic fn directoryMut(self: mut _, path: String) -> own Directory

    export intrinsic fn workingDirectory(self: read _) -> read Directory

    export intrinsic fn workingDirectoryMut(self: mut _) -> own Directory

    // the native paths of the roots of the file system. Names, not facts, like Directory.entries
    export intrinsic fn roots(self: read _) -> own Array<String>
}
