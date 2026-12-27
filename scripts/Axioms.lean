/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
import BrickellDavenport1991
import Lean

/-! Fails if a declaration of the library depends on an axiom other than Lean's three standard
ones, for example through `sorry` or `native_decide`. -/

open Lean

#print axioms BrickellDavenport1991.determines_or_free
#print axioms BrickellDavenport1991.IsIdeal.existsUnique_matroid
#print axioms BrickellDavenport1991.IsIdeal.determines_congr
#print axioms BrickellDavenport1991.IsIdeal.exists_connected_matroid
#print axioms BrickellDavenport1991.IsIdeal.card_eq_of_not_determines
#print axioms BrickellDavenport1991.nearTable_not_isPerfect
#print axioms BrickellDavenport1991.IsIdeal.exists_port
#print axioms BrickellDavenport1991.minimal_port_iff
#print axioms BrickellDavenport1991.isIdeal_port
#print axioms BrickellDavenport1991.not_isIdeal_pathAccess
#print axioms BrickellDavenport1991.no_matroid_unneeded

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`BrickellDavenport1991).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        let axs ← Elab.Command.liftCoreM (collectAxioms c)
        if axs.any (!allowed.contains ·) then bad := bad.push (c, axs)
  if n == 0 then throwError "no declaration was checked"
  unless bad.isEmpty do throwError "declarations with other axioms: {bad}"
  logInfo m!"{n} declarations checked"
