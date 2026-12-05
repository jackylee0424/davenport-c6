import Lean

/-!
# `native_theorem`: kernel-only native evaluation

`native_theorem thm : c` (for a closed `Bool` constant `c` defined in an *imported* module)
adds `thm : c = true` with proof `Lean.ofReduceBool c true (Eq.refl true)`, sent directly to
the kernel. The kernel evaluates `c` once with the compiled code; the elaborator does not
evaluate it a second time. The only axioms involved are `Lean.ofReduceBool` (and
`Lean.trustCompiler`, on which it depends).
-/

namespace DavenportC6

syntax (name := nativeTheorem) "native_theorem " ident " : " ident : command

open Lean Elab Command in
@[command_elab nativeTheorem] def elabNativeTheorem : CommandElab := fun stx => do
  let n := stx[1].getId
  let c ← liftCoreM <| realizeGlobalConstNoOverload stx[3]
  let ns ← getCurrNamespace
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst c) (mkConst ``Bool.true)
  let val := mkApp3 (mkConst ``Lean.ofReduceBool) (mkConst c) (mkConst ``Bool.true)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  liftCoreM <| addDecl (Declaration.thmDecl
    { name := ns ++ n, levelParams := [], type := ty, value := val })

end DavenportC6
