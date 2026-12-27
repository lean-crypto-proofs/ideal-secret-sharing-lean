/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import BrickellDavenport1991.Matroid
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Examples

An access structure without an ideal scheme, and an ideal scheme that does not come from a matroid
because some participants are not needed.
-/

@[expose] public section

namespace BrickellDavenport1991

/-- Four participants `1, 2, 3, 4` in a row. A group knows the secret if it has two neighbours. -/
def pathAccess (A : Set (Fin 5)) : Prop := (1 ∈ A ∧ 2 ∈ A) ∨ (2 ∈ A ∧ 3 ∈ A) ∨ (3 ∈ A ∧ 4 ∈ A)

theorem connected_pathAccess : Connected 0 pathAccess := by
  intro x hx
  fin_cases x
  · exact absurd rfl hx
  · exact ⟨{2}, by simp, by simp [pathAccess], by simp [pathAccess]⟩
  · exact ⟨{1}, by simp, by simp [pathAccess], by simp [pathAccess]⟩
  · exact ⟨{4}, by simp, by simp [pathAccess], by simp [pathAccess]⟩
  · exact ⟨{3}, by simp, by simp [pathAccess], by simp [pathAccess]⟩

/-- **No ideal scheme for four participants in a row.** Some share must be longer than the secret.
-/
theorem not_isIdeal_pathAccess {K : Fin 5 → Type*} (C : Set (∀ e, K e)) :
    ¬ IsIdeal C 0 pathAccess := by
  intro h
  obtain ⟨M, ⟨hM, hcl⟩, -⟩ := h.existsUnique_matroid connected_pathAccess
  have pivot : ∀ {A x}, x ≠ 0 → 0 ∉ A → ¬ pathAccess A → pathAccess (insert x A) →
      Determines C (insert 0 A) x := fun hx hs hA hA' ↦ (h.pivot hx hs hA hA').2
  -- The secret and the share of 1 determine the shares of 2, then 3, then 4.
  have h2 : Determines C {0, 1} 2 :=
    pivot (by decide) (by simp) (by simp [pathAccess]) (by simp [pathAccess])
  have h3 : Determines C {0, 1} 3 :=
    (pivot (A := {2}) (by decide) (by simp) (by simp [pathAccess]) (by simp [pathAccess])).trans
      (by rintro b (rfl | rfl); exacts [.of_mem (by simp), h2])
  have h4 : Determines C {0, 1} 4 :=
    (pivot (A := {3}) (by decide) (by simp) (by simp [pathAccess]) (by simp [pathAccess])).trans
      (by rintro b (rfl | rfl); exacts [.of_mem (by simp), h3])
  -- The group of 1 and 4 does not know the secret, so the share of 1 determines the share of 4.
  have h14 : Determines C {1} 4 := by
    by_contra hn
    have := M.closure_exchange (X := {1}) (e := 4) (f := 0)
      ⟨(hcl _ _).2 h4, fun h' ↦ hn ((hcl _ _).1 h')⟩
    have h' := (h.determines_iff (by simp)).1 ((hcl _ _).1 this.1)
    simp [pathAccess] at h'
  -- Then 1 can stand in for 4 in the group of 3 and 4.
  have h13 : Determines C {1, 3} 0 :=
    (h.reconstruct {3, 4} (by simp) (by simp [pathAccess])).trans
      (by rintro b (rfl | rfl); exacts [.of_mem (by simp), h14.mono (by simp)])
  have h' := (h.determines_iff (by simp)).1 h13
  simp [pathAccess] at h'

/-- A scheme for a secret with three values, in column 0. Participant 1 has the secret. Participant
2 has a random value, and participant 3 knows only if it is zero. -/
def unneededTable : Set (Fin 4 → Fin 3) := {c | c 1 = c 0 ∧ c 3 = if c 2 = 0 then 0 else 1}

/-- **The theorem needs that every participant is needed.** `unneededTable` is ideal, but its shares
do not come from a matroid: participant 2 can compute the share of 3, but not the other way round.
-/
theorem no_matroid_unneeded : IsIdeal unneededTable 0 (fun A ↦ 1 ∈ A) ∧
    ¬ ∃ M : Matroid (Fin 4), ∀ A x, x ∈ M.closure A ↔ Determines unneededTable A x := by
  refine ⟨⟨⟨⟨0, by simp [unneededTable]⟩, inferInstance, ?_, ?_⟩, fun _ ↦ inferInstance,
    fun _ ↦ le_rfl⟩, ?_⟩
  · intro A _ h c hc d hd e
    rw [← hc.1, ← hd.1, e 1 h]
  · intro A hs h c hc k
    refine ⟨![k, k, c 2, c 3], ⟨rfl, hc.2⟩, fun e he ↦ ?_, rfl⟩
    fin_cases e
    exacts [absurd he hs, absurd he h, rfl, rfl]
  · rintro ⟨M, hM⟩
    have h : (3 : Fin 4) ∈ M.closure (insert 2 ∅) \ M.closure ∅ := by
      refine ⟨(hM _ _).2 fun c hc d hd e ↦ ?_, fun h ↦ ?_⟩
      · rw [hc.2, hd.2, e 2 (by simp)]
      · have := (hM _ _).1 h ![0, 0, 0, 0] (by simp [unneededTable]) ![0, 0, 1, 1]
          (by simp [unneededTable]) (by simp)
        simp at this
    have := (hM _ _).1 (M.closure_exchange h).1 ![0, 0, 1, 1] (by simp [unneededTable])
      ![0, 0, 2, 1] (by simp [unneededTable]) (by simp)
    simp at this

end BrickellDavenport1991
