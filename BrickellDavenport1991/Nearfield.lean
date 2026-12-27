/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import BrickellDavenport1991.Matroid
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

/-!
# Nearfields

Theorem 2 of the paper is about matroids represented over a right nearfield, which is like a field,
but with only one of the two distributive laws. The paper gives no proof. For a field, a table with
a row for each vector `u`, whose entries are the products of `u` with the given vectors, is an ideal
scheme (`isIdeal_port`). Here is an example where the same table fails for a nearfield.
-/

@[expose] public section

namespace BrickellDavenport1991

/-- A right nearfield (p. 280): the nonzero elements are a group under multiplication, and
`(a + b) * c = a * c + b * c`. -/
class RightNearfield (R : Type*) extends AddCommGroup R, GroupWithZero R where
  protected add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c

variable {R : Type*} [RightNearfield R] {ι E : Type*} [Fintype ι]

/-- The dot product `u · v`. -/
def dot (u v : ι → R) : R := ∑ i, u i * v i

/-- The vector of `x` depends on the vectors of `A` if every `u` with `u · a = 0` for all of them
also has `u · x = 0` (p. 280). -/
def DependsOn (v : E → ι → R) (A : Set E) (x : E) : Prop :=
  ∀ u : ι → R, (∀ a ∈ A, dot u (v a) = 0) → dot u (v x) = 0

/-- The table with a row for each `u`, whose entry in column `e` is `u · v e`. -/
def nearTable (v : E → ι → R) : Set (E → R) := Set.range fun u e ↦ dot u (v e)

theorem dot_sub (u u' v : ι → R) : dot (u - u') v = dot u v - dot u' v := by
  rw [eq_sub_iff_add_eq, dot, dot, dot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RightNearfield.add_mul, Pi.sub_apply, sub_add_cancel]

/-- In the table, a group can compute an entry exactly when its vector depends on theirs. -/
theorem determines_nearTable {v : E → ι → R} {A : Set E} {x : E} :
    Determines (nearTable v) A x ↔ DependsOn v A x := by
  have zero : ∀ w : ι → R, dot 0 w = 0 := fun w ↦ by simp [dot]
  constructor
  · intro h u hu
    exact (h _ ⟨u, rfl⟩ _ ⟨0, rfl⟩ fun a ha ↦ (hu a ha).trans (zero _).symm).trans (zero _)
  · rintro h _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ e
    have := h (u - u') fun a ha ↦ by rw [dot_sub, sub_eq_zero]; exact e a ha
    rwa [dot_sub, sub_eq_zero] at this

/-! ### The nearfield with nine elements -/

/-- The elements `a + b i`, where `a` and `b` are integers modulo 3 and `i² = -1`. -/
def R9 : Type := Fin 3 × Fin 3

namespace R9

instance : DecidableEq R9 := inferInstanceAs (DecidableEq (Fin 3 × Fin 3))
instance : Fintype R9 := inferInstanceAs (Fintype (Fin 3 × Fin 3))

/-- The product. If `y` is not a square, `x` is replaced by its conjugate. -/
def mul (x y : R9) : R9 :=
  if y.1 * y.1 + y.2 * y.2 = 2 then (x.1 * y.1 + x.2 * y.2, x.1 * y.2 - x.2 * y.1)
  else (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The inverse. -/
def inv (x : R9) : R9 := if x.1 * x.1 + x.2 * x.2 = 2 then (x.1 * 2, x.2 * 2) else (x.1, -x.2)

instance : Add R9 := ⟨fun x y ↦ (x.1 + y.1, x.2 + y.2)⟩
instance : Zero R9 := ⟨(0, 0)⟩
instance : Neg R9 := ⟨fun x ↦ (-x.1, -x.2)⟩
instance : Mul R9 := ⟨mul⟩
instance : One R9 := ⟨(1, 0)⟩
instance : Inv R9 := ⟨inv⟩

instance : RightNearfield R9 where
  add_assoc := by decide +kernel
  zero_add := by decide +kernel
  add_zero := by decide +kernel
  add_comm := by decide +kernel
  neg_add_cancel := by decide +kernel
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  zero_mul := by decide +kernel
  mul_zero := by decide +kernel
  exists_pair_ne := ⟨0, 1, by decide +kernel⟩
  inv_zero := by decide +kernel
  mul_inv_cancel := by decide +kernel
  add_mul := by decide +kernel

/-- Four vectors. -/
def vec : Fin 4 → Fin 3 → R9 :=
  ![![(1, 0), (1, 0), (1, 0)], ![(1, 0), (1, 1), (0, 0)], ![(1, 0), (0, 0), (0, 1)],
    ![(1, 0), (0, 1), (1, 2)]]

theorem forall_vec {p : (Fin 3 → R9) → Prop} (h : ∀ a b c, p ![a, b, c]) (u : Fin 3 → R9) :
    p u := by
  have : u = ![u 0, u 1, u 2] := by
    funext i
    fin_cases i <;> rfl
  exact this ▸ h _ _ _

theorem dot_eq (a b c : R9) (e : Fin 4) :
    dot ![a, b, c] (vec e) = a * vec e 0 + b * vec e 1 + c * vec e 2 := by
  simp [dot, Fin.sum_univ_three]

/-- Three of the vectors determine the fourth, and fewer do not. -/
theorem dependsOn_vec {A : Set (Fin 4)} {x : Fin 4} (hx : x ∉ A) :
    DependsOn vec A x ↔ A = {x}ᶜ := by
  have h₁ : ∀ x : Fin 4, ∀ a b c : R9,
      (∀ y, y ≠ x → a * vec y 0 + b * vec y 1 + c * vec y 2 = 0) →
      a * vec x 0 + b * vec x 1 + c * vec x 2 = 0 := by decide +kernel
  have h₂ : ∀ x y : Fin 4, x ≠ y → ∃ a b c : R9,
      (∀ z, z ≠ x → z ≠ y → a * vec z 0 + b * vec z 1 + c * vec z 2 = 0) ∧
      a * vec x 0 + b * vec x 1 + c * vec x 2 ≠ 0 := by decide +kernel
  constructor
  · intro h
    refine Set.Subset.antisymm (fun a ha h' ↦ hx (h' ▸ ha)) fun y hy ↦ ?_
    by_contra hyA
    obtain ⟨a, b, c, h0, hne⟩ := h₂ x y (Ne.symm hy)
    refine hne ?_
    rw [← dot_eq]
    refine h _ fun z hz ↦ ?_
    rw [dot_eq]
    exact h0 z (fun h' ↦ hx (h' ▸ hz)) fun h' ↦ hyA (h' ▸ hz)
  · rintro rfl
    refine forall_vec fun a b c h ↦ ?_
    rw [dot_eq]
    exact h₁ x a b c fun y hy ↦ by rw [← dot_eq]; exact h y hy

end R9

/-- **The obvious proof of Theorem 2 fails for nearfields.** Over the nearfield with nine elements,
some four vectors represent a matroid whose only circuit has all four points, so it is connected.
But their table is not a perfect scheme for the secret 2, whatever the access structure: the group
of 0 and 1 cannot compute the secret, but can exclude some of its values. (This matroid does have
ideal schemes, from vectors over a field. So Theorem 2 itself is not refuted.) -/
theorem nearTable_not_isPerfect : Function.Injective R9.vec ∧
    (∃ M : Matroid (Fin 4), M.E = Set.univ ∧ (∀ D, M.IsCircuit D ↔ D = Set.univ) ∧
      ∀ A x, x ∈ M.closure A ↔ DependsOn R9.vec A x) ∧
    ∀ Γ, ¬ IsPerfect (nearTable R9.vec) 2 Γ := by
  refine ⟨by decide +kernel, ?_, fun Γ h ↦ ?_⟩
  · obtain ⟨M, hM, hcl⟩ := exists_matroid_of_exchange (D := DependsOn R9.vec)
      (fun h ↦ determines_nearTable.1 (.of_mem h))
      (fun h hAB ↦ determines_nearTable.1 ((determines_nearTable.2 h).mono hAB))
      (fun h hB ↦ determines_nearTable.1 ((determines_nearTable.2 h).trans fun b hb ↦
        determines_nearTable.2 (hB b hb)))
      (by
        intro A x y h hn
        have hyA : y ∉ A := fun h' ↦ hn (determines_nearTable.1 (.of_mem h'))
        by_cases hxy : x = y
        · exact determines_nearTable.1 (.of_mem (.inl hxy))
        have hy : y ∉ insert x A := by simp [hyA, Ne.symm hxy]
        have hxA : x ∉ A := fun h' ↦ hn (by rwa [Set.insert_eq_of_mem h'] at h)
        rw [R9.dependsOn_vec hy] at h
        rw [R9.dependsOn_vec (by simp [hxA, hxy])]
        ext e
        have := Set.ext_iff.1 h e
        simp only [Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at this ⊢
        by_cases h₁ : e = x
        · simp [h₁, hxA, hxy]
        · by_cases h₂ : e = y
          · simp [h₂, Ne.symm hxy]
          · simp_all)
    refine ⟨M, hM, fun D ↦ ?_, hcl⟩
    have circ : ∀ D, M.IsCircuit D → D = Set.univ := by
      intro D hD
      obtain ⟨x, hx⟩ := hD.nonempty
      have := (R9.dependsOn_vec (by simp)).1
        ((hcl _ _).1 (hD.mem_closure_sdiff_singleton_of_mem hx))
      rw [← Set.insert_eq_of_mem hx, ← Set.insert_sdiff_singleton, this]
      ext e
      simp [em]
    refine ⟨circ D, ?_⟩
    rintro rfl
    obtain ⟨D, -, hD, -⟩ := M.exists_isCircuit_of_mem_closure (e := 0) (X := {0}ᶜ)
      ((hcl _ _).2 ((R9.dependsOn_vec (by simp)).2 rfl)) (by simp)
    exact circ D hD ▸ hD
  · by_cases hΓ : Γ {0, 1}
    · have := (R9.dependsOn_vec (by simp)).1
        (determines_nearTable.1 (h.reconstruct {0, 1} (by simp) hΓ))
      have : (3 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := this ▸ by simp
      simp at this
    · have key : ∀ a b c : R9, a * R9.vec 0 0 + b * R9.vec 0 1 + c * R9.vec 0 2 = 0 →
          a * R9.vec 1 0 + b * R9.vec 1 1 + c * R9.vec 1 2 = 0 →
          a * R9.vec 2 0 + b * R9.vec 2 1 + c * R9.vec 2 2 ≠ 1 := by decide +kernel
      obtain ⟨_, ⟨u, rfl⟩, h0, h1⟩ := h.private' {0, 1} (by simp) hΓ _ ⟨0, rfl⟩ 1
      have zero : ∀ e, dot 0 (R9.vec e) = 0 := fun e ↦ by simp [dot]
      revert h0 h1 u
      refine R9.forall_vec fun a b c h0 h1 ↦ ?_
      have e₀ := h0 0 (by simp)
      have e₁ := h0 1 (by simp)
      simp only [zero, R9.dot_eq] at e₀ e₁ h1
      exact key a b c e₀ e₁ h1

end BrickellDavenport1991
