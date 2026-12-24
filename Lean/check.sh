#!/usr/bin/env bash
# Build the default library or the named Lean modules, including dependencies.
set -e
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"

# Independent builds can race when replacing .olean files. Keep the lock
# on an inherited descriptor so the kernel releases it when the build exits.
exec 9>>"$HOME/.qcert-build-1.lock"
if command -v flock >/dev/null; then
  flock 9
else
  python3 -c 'import fcntl; fcntl.flock(9, fcntl.LOCK_EX)'
fi

seconds=7200
if [ "$#" -gt 0 ]; then seconds=14400; fi
mods=()
for f in "$@"; do
  m=${f#./}
  m=${m%.lean}
  mods+=("${m//\//.}")
done

set -- lake build "${mods[@]}"
if command -v timeout >/dev/null; then
  exec timeout "$seconds" "$@"
elif command -v gtimeout >/dev/null; then
  exec gtimeout "$seconds" "$@"
fi
exec "$@"
