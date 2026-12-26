import Lake
open Lake DSL

package CertNum01 where
  fixedToolchain := true

require floatlib from git "https://github.com/lean-dojo/FloatLib.git" @ "cae852a3ad458573386ec4574c0a46960fb5ac30"
require SymLean from git "https://github.com/lean-dojo/SymLean.git" @ "27d1ee4cf3ecfca6255ab19679a7850be10caa10" with
  NameMap.empty.insert `certificates "kernel"
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib KernelSmoke
