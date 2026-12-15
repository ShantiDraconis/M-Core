#!/bin/sh
set -eu
mkdir -p /data/formal/p06
(
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone --no-checkout https://github.com/ShantiDraconis/m-core-p-vs-np.git "$work/repo"
cd "$work/repo"
git checkout --detach 30707e68367460041a3106211f3150db38c236cd
test "$(git rev-parse HEAD)" = "30707e68367460041a3106211f3150db38c236cd"
lean --version
test -f lake-manifest.json || lake update
lake exe cache get
lake build MCore.Real.P02BoundedComputationSoundness
lake env lean lean/MCore/Real/P02BoundedComputationClose.lean
echo P06_SNAPSHOT_COMPILED 30707e68367460041a3106211f3150db38c236cd P02BoundedComputationClose
) > /data/formal/p06/P02BoundedComputationClose.log 2>&1 || { tail -40 /data/formal/p06/P02BoundedComputationClose.log; exit 1; }
tail -10 /data/formal/p06/P02BoundedComputationClose.log
(
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone --no-checkout https://github.com/ShantiDraconis/m-core-p-vs-np.git "$work/repo"
cd "$work/repo"
git checkout --detach 44e3327a893710060c34d7ad149c16c9d66d316d
test "$(git rev-parse HEAD)" = "44e3327a893710060c34d7ad149c16c9d66d316d"
lean --version
test -f lake-manifest.json || lake update
lake exe cache get
lake build MCore.Real.P01FullVerifierTraversal
lake env lean lean/MCore/Real/P01FullVerifierPhysical.lean
echo P06_SNAPSHOT_COMPILED 44e3327a893710060c34d7ad149c16c9d66d316d P01FullVerifierPhysical
) > /data/formal/p06/P01FullVerifierPhysical.log 2>&1 || { tail -40 /data/formal/p06/P01FullVerifierPhysical.log; exit 1; }
tail -10 /data/formal/p06/P01FullVerifierPhysical.log
