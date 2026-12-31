#!/data/data/com.termux/files/usr/bin/bash
# Compiles and runs the integration test programs inside of termux, which cannot easily run the actual tests.
# usage: run-programs.sh <directory of the toolchain> <directory with the programs> [--compile-only [<target>]]
# The target defaults to android, which is the only one whose executables run in termux.
set -u

toolchain="$(realpath "$1")"
programs="$(realpath "$2")"
compile_only="${3:-}"
target="${4:-aarch64-linux-android}"
work_directory="$(mktemp -d)"
failed=()

# all of them in one project, so that the standard library is compiled only once
{
	echo "build-directory: build"
	echo "modules:"
	for program in "$programs"/*/
	do
		further_modules=()
		for module in "$program"/modules/*/
		do
			[ -d "$module" ] || continue
			further_modules+=("$(basename "$module")")
			echo "  $(basename "$module"):"
			echo "    sources: \"${module}src\""
			if [ -f "${module}uses.txt" ]
			then
				echo "    uses: [$(tr -d '\r' < "${module}uses.txt" | paste -s -d , -)]"
			fi
		done
		if [ -f "${program}uses.txt" ]
		then
			while IFS= read -r used_module
			do
				[ -z "$used_module" ] || further_modules+=("$used_module")
			done < <(tr -d '\r' < "${program}uses.txt")
		fi
		echo "  $(basename "$program"):"
		echo "    sources: \"$program/src\""
		echo "    uses: [$(IFS=,; echo "${further_modules[*]:-}")]"
	done
	echo "executables:"
	for program in "$programs"/*/
	do
		echo "  $(basename "$program"):"
		echo "    module: $(basename "$program")"
	done
} > "$work_directory/emerge-project.yml"

if ! "$toolchain/bin/emerge-toolchain" compile-project --project "$work_directory/emerge-project.yml" --target "$target" > "$work_directory/compiler.txt" 2>&1
then
	echo "the programs don't compile:"
	tail -n 100 "$work_directory/compiler.txt"
	rm -rf "$work_directory"
	exit 1
fi

for program in "$programs"/*/
do
	name="$(basename "$program")"
	out="$work_directory/$name"
	mkdir "$out"
	if ! cp "$work_directory/build/$target/debug/$name" "$out/runnable"
	then
		echo "$name: there is no executable"
		failed+=("$name")
		continue
	fi

	# android 10 and newer don't start the program otherwise
	if [ "$target" = "aarch64-linux-android" ] && ! "$PREFIX/bin/llvm-readelf" --program-headers --wide "$out/runnable" | grep -qE '^ +TLS .* 0x40$'
	then
		echo "$name: the thread local storage is not aligned to 64 bytes"
		failed+=("$name")
		continue
	fi

	if [ "$compile_only" = "--compile-only" ]
	then
		echo "$name: compiles"
		continue
	fi

	expected_exit_code=0
	if [ -f "$program/expected-exit-code.txt" ]
	then
		expected_exit_code="$(tr -d '[:space:]' < "$program/expected-exit-code.txt")"
	fi

	tr -d '\r' < "$program/expected-stdout.txt" > "$out/expected-stdout.txt"
	arguments=()
	environment=()
	if [ -f "$program/arguments.txt" ]
	then
		mapfile -t arguments < <(tr -d '\r' < "$program/arguments.txt")
	fi
	if [ -f "$program/environment.txt" ]
	then
		mapfile -t environment < <(tr -d '\r' < "$program/environment.txt")
	fi
	exit_code=0
	(cd "$out" && env "${environment[@]}" ./runnable "${arguments[@]}" < /dev/null > stdout.txt 2> stderr.txt) || exit_code=$?
	if [ "$exit_code" -eq "$expected_exit_code" ] && diff "$out/expected-stdout.txt" <(tr -d '\r' < "$out/stdout.txt")
	then
		echo "$name: ok"
	else
		echo "$name: exit code $exit_code, expected $expected_exit_code; stderr:"
		cat "$out/stderr.txt"
		failed+=("$name")
	fi
done

rm -rf "$work_directory"
if [ "${#failed[@]}" -gt 0 ]
then
	echo "failed: ${failed[*]}"
	exit 1
fi
