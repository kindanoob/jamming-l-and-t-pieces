import Jam.ArmsZones
/-!
# Long certificates in parts

A long certificate needs much memory. Here a tree may end in a "hole": a list of constraints for
which another theorem already shows that they contradict each other.
-/
namespace Jam

/-- The clauses contradict each other. -/
def Contra (cl : List Clause) : Prop := ∀ vs : List Int, ¬ ∀ c ∈ cl, Holds (1 :: vs) c

/-- Together with the constraints `C`, the packed clauses contradict each other. -/
def Closed (pcl : List (List (List Int))) (C : List Int) : Prop :=
  ∀ vs : List Int, (∀ c ∈ pcl, PHolds (1 :: vs) c) → ¬ AllCome (1 :: vs) C

theorem closed_of_run {pcl : List (List (List Int))} {C : List Int} (cert : List Nat)
    (h : (run pcl 100 (0, 0, cert) C).isSome = true) : Closed pcl C := by
  intro vs hcl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  exact run_sound hcl _ _ _ _ ht

/-- Digit 0: a leaf. Digit 1: split on a clause. Any other digit: a hole. -/
def runH (cl : List (List (List Int))) (H : List (List Int)) : Nat → Stream → List Int →
    Option Stream
  | 0, _, _ => none
  | n + 1, s, C =>
    match next s with
    | (0, s) => match next s with
      | (m, s) => match combine C m s 0 0 with
        | (K, x, s) => match leaf K x with
          | true => some s
          | false => none
    | (1, s) => match next s with
      | (i, s) => match cl[i]? with
        | none => none
        | some c => each (runH cl H n) C c s
    | (_, s) => match next s with
      | (i, s) => match H[i]? with
        | none => none
        | some D => match D == C with
          | true => some s
          | false => none

theorem runH_sound {vs : List Int} {cl : List (List (List Int))} {H : List (List Int)}
    (hcl : ∀ c ∈ cl, PHolds (1 :: vs) c) (hH : ∀ D ∈ H, ¬ AllCome (1 :: vs) D) :
    ∀ n s C t, runH cl H n s C = some t → ¬ AllCome (1 :: vs) C
  | 0, _, _, _, h => by cases h
  | n + 1, s, C, t, h => by
    intro hC
    have ih := runH_sound hcl hH n
    unfold runH at h
    split at h
    · dsimp only at h
      split at h
      · next hb =>
        refine leaf_sound hb (combine_comes hC _ _ 0 0 ⟨[], rfl, ?_, ?_⟩)
        · intro c hc; cases hc
        · rw [ev_nil]; exact Int.le_refl 0
      · cases h
    · dsimp only at h
      split at h
      · cases h
      · next c hc => exact each_sound ih hC _ _ _ h (hcl _ (List.mem_of_getElem? hc))
    · dsimp only at h
      split at h
      · cases h
      · next D hD =>
        split at h
        · next he => exact hH D (List.mem_of_getElem? hD) (eq_of_beq he ▸ hC)
        · cases h

theorem contra_of_parts {cl : List Clause} {pcl : List (List (List Int))} (cuts : List Form)
    (H : List (List Int)) (cert : List Nat)
    (hs : (cl ++ cuts.map cutClause).all smallClause = true)
    (hp : (cl ++ cuts.map cutClause).map packClause = pcl) (hH : ∀ D ∈ H, Closed pcl D)
    (h : (runH pcl H 100 (0, 0, cert) []).isSome = true) : Contra cl := by
  intro vs hcl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have hcl := cuts_hold vs hcl (cuts := cuts)
  have hP : ∀ c ∈ pcl, PHolds (1 :: vs) c := by
    intro c' hc'
    subst hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    exact holds_pack (List.all_eq_true.1 hs c hc) (hcl c hc)
  exact runH_sound hP (fun D hD => hH D hD vs hP) _ _ _ _ ht (by intro f hf; cases hf)

end Jam
