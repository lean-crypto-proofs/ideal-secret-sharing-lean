/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Perfect and ideal secret sharing schemes

A scheme is a table. Its columns are the secret `s` and the participants, and each row is one way of
giving out a secret and its shares. There are no probabilities: a group of participants learns
nothing if every secret is still possible, given its shares.
-/

@[expose] public section

namespace BrickellDavenport1991

variable {E : Type*} {K : E → Type*}

/-- In the table `C`, the entries of a row in the columns `A` determine its entry in column `x`. -/
def Determines (C : Set (∀ e, K e)) (A : Set E) (x : E) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, (∀ e ∈ A, c e = d e) → c x = d x

/-- In the table `C`, the entries of a row in the columns `A` say nothing about its entry in column
`x`: every value is possible. -/
def Free (C : Set (∀ e, K e)) (A : Set E) (x : E) : Prop :=
  ∀ c ∈ C, ∀ k : K x, ∃ d ∈ C, (∀ e ∈ A, d e = c e) ∧ d x = k

/-- The table `C` is a perfect secret sharing scheme for the secret `s` and the access structure
`Γ`: the groups in `Γ` can compute the secret, and the others learn nothing about it. Only the
groups without `s` matter. -/
structure IsPerfect (C : Set (∀ e, K e)) (s : E) (Γ : Set E → Prop) : Prop where
  nonempty : C.Nonempty
  nontrivial : Nontrivial (K s)
  reconstruct : ∀ A, s ∉ A → Γ A → Determines C A s
  private' : ∀ A, s ∉ A → ¬ Γ A → Free C A s

/-- A perfect scheme is ideal if no share is longer than the secret. -/
structure IsIdeal (C : Set (∀ e, K e)) (s : E) (Γ : Set E → Prop) : Prop
    extends IsPerfect C s Γ where
  finite : ∀ x, Finite (K x)
  card_le : ∀ x, Nat.card (K x) ≤ Nat.card (K s)

/-- Every participant is needed: it completes some group that is not in the access structure. -/
def Connected (s : E) (Γ : Set E → Prop) : Prop :=
  ∀ x, x ≠ s → ∃ A, s ∉ A ∧ ¬ Γ A ∧ Γ (insert x A)

variable {C : Set (∀ e, K e)} {A B : Set E} {x y s : E} {Γ : Set E → Prop}

theorem Determines.of_mem (h : x ∈ A) : Determines C A x := fun _ _ _ _ e ↦ e x h

theorem Determines.mono (h : Determines C A x) (hAB : A ⊆ B) : Determines C B x :=
  fun c hc d hd e ↦ h c hc d hd fun a ha ↦ e a (hAB ha)

theorem Determines.trans (h : Determines C B x) (hB : ∀ b ∈ B, Determines C A b) :
    Determines C A x :=
  fun c hc d hd e ↦ h c hc d hd fun b hb ↦ hB b hb c hc d hd e

theorem Free.mono (h : Free C B x) (hAB : A ⊆ B) : Free C A x := by
  intro c hc k
  obtain ⟨d, hd, e, hk⟩ := h c hc k
  exact ⟨d, hd, fun a ha ↦ e a (hAB ha), hk⟩

theorem Free.not_determines [Nontrivial (K x)] (hC : C.Nonempty) (h : Free C A x) :
    ¬ Determines C A x := by
  intro hd
  obtain ⟨c, hc⟩ := hC
  obtain ⟨k, hk⟩ := exists_ne (c x)
  obtain ⟨d, hd', e, rfl⟩ := h c hc k
  exact hk (hd d hd' c hc e)

theorem IsPerfect.determines_iff (h : IsPerfect C s Γ) (hs : s ∉ A) : Determines C A s ↔ Γ A := by
  have := h.nontrivial
  refine ⟨fun hd ↦ ?_, h.reconstruct A hs⟩
  by_contra hA
  exact (h.private' A hs hA).not_determines h.nonempty hd

/-- An access structure of a perfect scheme is monotone. -/
theorem IsPerfect.mono (h : IsPerfect C s Γ) (hs : s ∉ B) (hAB : A ⊆ B) (hA : Γ A) : Γ B :=
  (h.determines_iff hs).1 ((h.reconstruct A (fun hs' ↦ hs (hAB hs')) hA).mono hAB)

/-- The map from the values in column `y` to the values in column `x`, when the columns `A` are
fixed, `y` is free, and `x` determines `y`. -/
theorem exists_injective (hC : C.Nonempty) (hy : Free C A y) (hx : Determines C (insert x A) y) :
    ∃ g : K y → K x, Function.Injective g := by
  obtain ⟨c, hc⟩ := hC
  choose d hd e hk using hy c hc
  refine ⟨fun k ↦ d k x, fun k k' h ↦ ?_⟩
  rw [← hk k, ← hk k']
  refine hx _ (hd k) _ (hd k') fun a ha ↦ ?_
  rcases ha with rfl | ha
  · exact h
  · rw [e k a ha, e k' a ha]

/-- **Exchange.** Fix the columns `A`. If `y` is free, `x` determines `y`, and `x` has no more
values than `y`, then `x` is free too, and `y` determines `x`. -/
theorem Free.exchange [Finite (K x)] (hcard : Nat.card (K x) ≤ Nat.card (K y)) (hy : Free C A y)
    (hx : Determines C (insert x A) y) : Free C A x ∧ Determines C (insert y A) x := by
  have key : ∀ c ∈ C, ∃ g : K y → K x, Function.Surjective g ∧
      ∀ k, ∃ d ∈ C, (∀ e ∈ A, d e = c e) ∧ d y = k ∧ d x = g k := by
    intro c hc
    choose d hd e hk using hy c hc
    have inj : Function.Injective fun k ↦ d k x := by
      intro k k' h
      rw [← hk k, ← hk k']
      refine hx _ (hd k) _ (hd k') fun a ha ↦ ?_
      rcases ha with rfl | ha
      · exact h
      · rw [e k a ha, e k' a ha]
    exact ⟨_, (inj.bijective_of_nat_card_le hcard).2, fun k ↦ ⟨d k, hd k, e k, hk k, rfl⟩⟩
  constructor
  · intro c hc k
    obtain ⟨g, hg, hd⟩ := key c hc
    obtain ⟨l, rfl⟩ := hg k
    obtain ⟨d, hd, e, -, h⟩ := hd l
    exact ⟨d, hd, e, h⟩
  · intro c hc c' hc' e
    obtain ⟨g, hg, hd⟩ := key c hc
    -- A row that agrees with `c` on `A` has the value of `g` at its entry in column `y`.
    have val : ∀ b ∈ C, (∀ a ∈ A, b a = c a) → b x = g (b y) := by
      intro b hb hbc
      obtain ⟨l, hl⟩ := hg (b x)
      obtain ⟨d, hd, e, hy', hx'⟩ := hd l
      have : d y = b y := hx d hd b hb fun a ha ↦ by
        rcases ha with rfl | ha
        · rw [hx', hl]
        · rw [e a ha, hbc a ha]
      rw [← this, hy', hl]
    rw [val c hc fun _ _ ↦ rfl,
      val c' hc' fun a ha ↦ (e a (Set.mem_insert_of_mem _ ha)).symm, e y (Set.mem_insert _ _)]

/-- The share of a participant that is needed is at least as long as the secret. -/
theorem IsPerfect.card_le_of_pivot (h : IsPerfect C s Γ) [Finite (K x)] (hx : x ≠ s) (hs : s ∉ A)
    (hA : ¬ Γ A) (hA' : Γ (insert x A)) : Nat.card (K s) ≤ Nat.card (K x) := by
  obtain ⟨g, hg⟩ := exists_injective h.nonempty (h.private' A hs hA)
    (h.reconstruct _ (by simp [hx.symm, hs]) hA')
  exact Nat.card_le_card_of_injective g hg

/-- In an ideal scheme where every participant is needed, all shares are as long as the secret. -/
theorem IsIdeal.card_eq (h : IsIdeal C s Γ) (hΓ : Connected s Γ) (x : E) :
    Nat.card (K x) = Nat.card (K s) := by
  by_cases hx : x = s
  · rw [hx]
  · obtain ⟨A, hs, hA, hA'⟩ := hΓ x hx
    have := h.finite x
    exact le_antisymm (h.card_le x) (h.card_le_of_pivot hx hs hA hA')

/-- If `x` turns a group that learns nothing into one that knows the secret, its share is free given
those of the group, and the group and the secret determine it. -/
theorem IsIdeal.pivot (h : IsIdeal C s Γ) (hx : x ≠ s) (hs : s ∉ A) (hA : ¬ Γ A)
    (hA' : Γ (insert x A)) : Free C A x ∧ Determines C (insert s A) x :=
  have := h.finite x
  (h.private' A hs hA).exchange (h.card_le x) (h.reconstruct _ (by simp [hx.symm, hs]) hA')

end BrickellDavenport1991
