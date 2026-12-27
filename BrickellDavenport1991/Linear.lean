/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import BrickellDavenport1991.Matroid
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Matroids of vectors give ideal secret sharing schemes

A partial converse, which is Theorem 2 of the paper for fields: if the matroid comes from vectors
over a finite field, its port is the access structure of an ideal scheme. A row of the table is a
linear form, applied to the vectors.
-/

@[expose] public section

namespace BrickellDavenport1991

variable {E F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The table with a row for each linear form `φ`, whose entry in column `e` is `φ (v e)`. -/
def linearTable (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V] (v : E → V) :
    Set (E → F) :=
  Set.range fun (φ : Module.Dual F V) e ↦ φ (v e)

variable {v : E → V} {A : Set E} {x : E}

theorem determines_linearTable (h : v x ∈ Submodule.span F (v '' A)) :
    Determines (linearTable F v) A x := by
  rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩ e
  have : Submodule.span F (v '' A) ≤ LinearMap.ker (φ - ψ) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    simpa [sub_eq_zero] using e a ha
  simpa [sub_eq_zero] using this h

theorem free_linearTable (h : v x ∉ Submodule.span F (v '' A)) : Free (linearTable F v) A x := by
  rintro _ ⟨φ, rfl⟩ k
  obtain ⟨ψ, hψ, hker⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨_, ⟨φ + ((k - φ (v x)) / ψ (v x)) • ψ, rfl⟩, fun a ha ↦ ?_, ?_⟩
  · have : ψ (v a) = 0 := hker (Submodule.subset_span ⟨a, ha, rfl⟩)
    simp [this]
  · simp [div_mul_cancel₀ _ hψ]

/-- **Vectors give ideal schemes.** For vectors over a finite field, the groups whose vectors span
the vector of the secret are the access structure of an ideal scheme. -/
theorem isIdeal_linearTable [Finite F] (v : E → V) (s : E) :
    IsIdeal (linearTable F v) s fun A ↦ v s ∈ Submodule.span F (v '' A) where
  nonempty := Set.range_nonempty _
  nontrivial := inferInstance
  reconstruct _ _ h := determines_linearTable h
  private' _ _ h := free_linearTable h
  finite _ := inferInstance
  card_le _ := le_rfl

/-- If a matroid is represented by vectors over a finite field, its port at any element is the
access structure of an ideal scheme. -/
theorem isIdeal_port [Finite F] {M : Matroid E} (v : E → V)
    (hv : ∀ A x, x ∈ M.closure A ↔ v x ∈ Submodule.span F (v '' A)) (s : E) :
    IsIdeal (linearTable F v) s (port M s) := by
  have : port M s = fun A ↦ v s ∈ Submodule.span F (v '' A) := funext fun A ↦ propext (hv A s)
  rw [this]
  exact isIdeal_linearTable v s

end BrickellDavenport1991
