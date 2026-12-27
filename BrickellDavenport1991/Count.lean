/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import BrickellDavenport1991.Dichotomy
public import Mathlib.Data.Fintype.Pi

/-!
# Probabilities come for free

Theorem 4 of the paper. The definition of a perfect scheme says only that every secret is possible.
If the dealer picks a row at random, every secret is also equally likely.
-/

@[expose] public section

namespace BrickellDavenport1991

variable {E : Type*} [Finite E] {K : E → Type*} {C : Set (∀ e, K e)} {s : E} {Γ : Set E → Prop}

/-- The number of rows that agree with a row `c` on the columns `A` does not depend on `c`. -/
theorem IsIdeal.exists_card (h : IsIdeal C s Γ) (hΓ : Connected s Γ) (A : Set E) :
    ∃ n, ∀ c ∈ C, {d ∈ C | ∀ e ∈ A, d e = c e}.ncard = n := by
  have hfin := h.finite
  induction hn : Aᶜ.ncard using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  subst hn
  by_cases hA : A = Set.univ
  · refine ⟨1, fun c hc ↦ ?_⟩
    rw [Set.ncard_eq_one]
    refine ⟨c, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hc, fun _ _ ↦ rfl⟩, fun d hd ↦ ?_⟩⟩
    exact funext fun e ↦ hd.2 e (hA ▸ Set.mem_univ e)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem A).1 hA
  obtain ⟨n, hn⟩ := ih _ (Set.ncard_lt_ncard (compl_lt_compl_iff_lt.2 (Set.ssubset_insert hx)))
    (insert x A) rfl
  rcases determines_or_free (ι := Unit) (C := fun _ ↦ C) (fun _ ↦ h) hΓ A x with hd | hf
  · refine ⟨n, fun c hc ↦ ?_⟩
    rw [← hn c hc]
    congr 1
    ext d
    refine and_congr_right fun hdC ↦ ⟨fun e a ha ↦ ?_, fun e a ha ↦ e a (.inr ha)⟩
    rcases ha with rfl | ha
    · exact hd () d hdC c hc e
    · exact e a ha
  · -- Split the rows by their entry in column `x`.
    have := Fintype.ofFinite (K x)
    refine ⟨Nat.card (K x) * n, fun c hc ↦ ?_⟩
    have hfib : ∀ k : K x, Nat.card {d : {d ∈ C | ∀ e ∈ A, d e = c e} // d.val x = k} = n := by
      intro k
      obtain ⟨d, hdC, hdA, hdk⟩ := hf () c hc k
      rw [← hn d hdC, ← Nat.card_coe_set_eq]
      refine Nat.card_congr ⟨fun ⟨⟨b, hb⟩, hk⟩ ↦ ⟨b, hb.1, fun a ha ↦ ?_⟩,
        fun ⟨b, hb⟩ ↦ ⟨⟨b, hb.1, fun a ha ↦ ?_⟩, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · rcases ha with rfl | ha
        · exact hk.trans hdk.symm
        · rw [hb.2 a ha, hdA a ha]
      · rw [hb.2 a (.inr ha), hdA a ha]
      · exact (hb.2 x (.inl rfl)).trans hdk
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.sigmaFiberEquiv fun d :
      {d ∈ C | ∀ e ∈ A, d e = c e} ↦ d.val x), Nat.card_sigma,
      Finset.sum_congr rfl fun k _ ↦ hfib k]
    simp

/-- **Theorem 4**, for every column and not only for the secret. Take an ideal scheme where every
participant is needed. If a group cannot compute the entry in column `x`, then, given its shares,
each value of that entry appears in the same number of rows. -/
theorem IsIdeal.card_eq_of_not_determines (h : IsIdeal C s Γ) (hΓ : Connected s Γ) {A : Set E}
    {x : E} (hA : ¬ Determines C A x) {c : ∀ e, K e} (hc : c ∈ C) :
    ∃ n, 0 < n ∧ ∀ k : K x, {d ∈ C | (∀ e ∈ A, d e = c e) ∧ d x = k}.ncard = n := by
  have hfin := h.finite
  have hf : Free C A x := by
    rcases determines_or_free (ι := Unit) (C := fun _ ↦ C) (fun _ ↦ h) hΓ A x with hd | hf
    exacts [(hA (hd ())).elim, hf ()]
  obtain ⟨n, hn⟩ := h.exists_card hΓ (insert x A)
  refine ⟨n, ?_, fun k ↦ ?_⟩
  · rw [← hn c hc, Set.ncard_pos (Set.toFinite _)]
    exact ⟨c, hc, fun _ _ ↦ rfl⟩
  · obtain ⟨d, hdC, hdA, hdk⟩ := hf c hc k
    rw [← hn d hdC]
    congr 1
    ext b
    refine and_congr_right fun _ ↦ ⟨fun ⟨e, hb⟩ a ha ↦ ?_, fun e ↦ ⟨fun a ha ↦ ?_, ?_⟩⟩
    · rcases ha with rfl | ha
      · rw [hb, hdk]
      · rw [e a ha, hdA a ha]
    · rw [e a (.inr ha), hdA a ha]
    · rw [e x (.inl rfl), hdk]

end BrickellDavenport1991
