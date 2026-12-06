package emerge.platform.fs

import emerge.std.fs.{Directory, FileSystem}

// The implementation of emerge.std.fs.FileSystem. Every function takes the token: anybody can call into
// emerge.platform, and without it these functions would grant authority over all files to whoever calls them.

export intrinsic fn openDirectory(borrow fs: read FileSystem, path: String) -> read Directory

export intrinsic fn openDirectoryMut(borrow fs: mut FileSystem, path: String) -> own Directory

export intrinsic fn openWorkingDirectory(borrow fs: read FileSystem) -> read Directory

export intrinsic fn openWorkingDirectoryMut(borrow fs: mut FileSystem) -> own Directory

export intrinsic fn rootPaths(borrow fs: read FileSystem) -> own Array<String>
