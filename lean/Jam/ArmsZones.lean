import Jam.UpperBase
/-!
# Unequal arms: from accepted certificates to a jam in every zone

The variables are `1, p, q, b, x, y`. A zone is a list of forms that are at least 0 there, together
with a layout.
-/
namespace Jam

def aP : Form := [0, 1]
def aQ : Form := [0, 0, 1]
def aB : Form := [0, 0, 0, 1]
/-- For whole numbers, a form is negative or at least 0. -/
def cutClause (f : Form) : Clause := [[lt f []], [f]]

/-- The clauses contradict each other, if the variables are whole numbers. The certificate may split
into the cases `f < 0` and `f ≥ 0` for any form `f` in a list. -/
def Refuted' (cl : List Clause) : Prop := ∃ cuts : List Form, Refuted (cl ++ cuts.map cutClause)

theorem cuts_hold {cl : List Clause} {cuts : List Form} (vs : List Int)
    (hcl : ∀ c ∈ cl, Holds (1 :: vs) c) :
    ∀ c ∈ cl ++ cuts.map cutClause, Holds (1 :: vs) c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact hcl c hc
  · obtain ⟨f, _, rfl⟩ := List.mem_map.1 hc
    by_cases hf : 0 ≤ ev (1 :: vs) f
    · exact ⟨[f], by simp [cutClause], by simpa [AllNonneg] using hf⟩
    · refine ⟨[lt f []], by simp [cutClause], ?_⟩
      intro g hg
      rw [List.mem_singleton.1 hg, ev_lt, ev_nil]; omega

theorem Refuted'.sound {cl : List Clause} (h : Refuted' cl) (vs : List Int)
    (hcl : ∀ c ∈ cl, Holds (1 :: vs) c) : False := by
  obtain ⟨cuts, h⟩ := h
  exact h.sound vs (cuts_hold vs hcl)

/-- An unknown further placement. -/
def newAt (r : Nat) : Place Form := (r, [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1])

/-- Some two placements in the list share a cell. -/
def pairHits (p q b : Form) : List (Place Form) → List (List Form)
  | [] => []
  | P :: rest => (rest.flatMap fun Q => (barsAt fadd [] p q b P).flatMap fun c =>
      (barsAt fadd [] p q b Q).map fun d => hitForms c d) ++ pairHits p q b rest

/-- Some placement leaves the board, or two of them share a cell. -/
def badClause (p q b : Form) (L : List (Place Form)) : Clause :=
  (L.flatMap fun P => (fitsForms p q b P).map fun f => [lt f []]) ++ pairHits p q b L

theorem allNonneg_fits {vs : List Int} {p q b : Form} {P : Place Form}
    (h : AllNonneg (1 :: vs) (fitsForms p q b P)) :
    Fits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) (evPlace (1 :: vs) P) := by
  simp only [AllNonneg, fitsForms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ev_le, ev_nil, ev_fadd, last, ev_wd, ev_ht] at h
  simp only [Fits, evPlace]
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

theorem pairHits_mem {p q b : Form} : ∀ {L : List (Place Form)} {vs : List Int},
    ¬ L.Pairwise (fun P Q => ¬ Hits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b)
      (evPlace (1 :: vs) P) (evPlace (1 :: vs) Q)) → Holds (1 :: vs) (pairHits p q b L)
  | [], _, h => absurd List.Pairwise.nil h
  | P :: rest, vs, h => by
    rw [List.pairwise_cons] at h
    by_cases hr : rest.Pairwise (fun P Q => ¬ Hits (ev (1 :: vs) p) (ev (1 :: vs) q)
      (ev (1 :: vs) b) (evPlace (1 :: vs) P) (evPlace (1 :: vs) Q))
    · have : ∃ Q ∈ rest, Hits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b)
          (evPlace (1 :: vs) P) (evPlace (1 :: vs) Q) := by
        refine Classical.byContradiction fun hn => h ⟨fun Q hQ hh => hn ⟨Q, hQ, hh⟩, hr⟩
      obtain ⟨Q, hQ, c, hc, d, hd, hh⟩ := this
      rw [← ev_barsAt] at hc hd
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
      exact ⟨hitForms c d, List.mem_append_left _ (List.mem_flatMap.2 ⟨Q, hQ,
        List.mem_flatMap.2 ⟨c, hc', List.mem_map.2 ⟨d, hd', rfl⟩⟩⟩), allNonneg_hit vs c d hh⟩
    · obtain ⟨alt, ha, hn⟩ := pairHits_mem hr
      exact ⟨alt, List.mem_append_right _ ha, hn⟩

/-- A zone and its layout. -/
abbrev Zone := List Form × List (Place Form)

/-- There are certificates that the layout jams the board everywhere in the zone. -/
def ZoneOK (z : Zone) : Prop :=
  z.2.all (fun P => Nat.blt P.1 4) = true ∧ Refuted' [[z.1], badClause aP aQ aB z.2] ∧
    ∀ r, r < 4 → Refuted' (freeClauses aP aQ aB [[z.1]] z.2 (newAt r))

theorem ev_drop (p q b x y : Int) (f : Form) (h : f.length ≤ 4) :
    ev [1, p, q, b, x, y] f = ev [1, p, q, b, 0, 0] f := by
  match f, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ => simp [ev]

/-- The forms of a zone only speak about the sizes. -/
def shortZone (z : Zone) : Bool :=
  z.1.all (fun f => Nat.ble f.length 4) &&
    z.2.all (fun P => Nat.ble P.2.1.length 4 && Nat.ble P.2.2.length 4)

theorem ZoneOK.good {z : Zone} (h : ZoneOK z) (hs : shortZone z = true) (p q b : Int)
    (hz : AllNonneg [1, p, q, b, 0, 0] z.1) :
    Good p q b (z.2.map (evPlace [1, p, q, b, 0, 0])) := by
  obtain ⟨h4, hb, hf⟩ := h
  simp only [shortZone, Bool.and_eq_true, List.all_eq_true] at hs h4
  have ep : ∀ x y, ev [1, p, q, b, x, y] aP = p := by intro x y; simp [ev, aP]
  have eq : ∀ x y, ev [1, p, q, b, x, y] aQ = q := by intro x y; simp [ev, aQ]
  have eb : ∀ x y, ev [1, p, q, b, x, y] aB = b := by intro x y; simp [ev, aB]
  have hbad : ¬ Holds [1, p, q, b, 0, 0] (badClause aP aQ aB z.2) := by
    intro hh
    refine hb.sound [p, q, b, 0, 0] ?_
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, List.mem_cons_self, hz⟩
    · rw [List.mem_singleton.1 hc]; exact hh
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hR
    refine ⟨Nat.le_of_ble_eq_true (h4 P hP), ?_⟩
    have := allNonneg_fits (vs := [p, q, b, 0, 0]) (p := aP) (q := aQ) (b := aB) (P := P) ?_
    · rw [ep, eq, eb] at this; exact this
    · intro f hfm
      refine Classical.byContradiction fun hn => hbad ⟨[lt f []], List.mem_append_left _
        (List.mem_flatMap.2 ⟨P, hP, List.mem_map.2 ⟨f, hfm, rfl⟩⟩), ?_⟩
      intro g hg
      rw [List.mem_singleton.1 hg, ev_lt, ev_nil]; omega
  · refine List.pairwise_map.2 (Classical.byContradiction fun hn => hbad ?_)
    have := pairHits_mem (vs := [p, q, b, 0, 0]) (p := aP) (q := aQ) (b := aB) (L := z.2)
      (by rw [ep, eq, eb]; exact hn)
    obtain ⟨alt, ha, hh⟩ := this
    exact ⟨alt, List.mem_append_right _ ha, hh⟩
  · rintro ⟨r, x, y⟩ hr hfit
    have e : evPlace [1, p, q, b, x, y] (newAt r) = (r, x, y) := by simp [evPlace, newAt, ev]
    have := free_sound [p, q, b, x, y] ((hf r hr).sound _) ?_ (by rw [ep, eq, eb, e]; exact hfit)
    · rw [ep, eq, eb, e] at this
      obtain ⟨R, hR, hh⟩ := this
      refine ⟨R, ?_, hh⟩
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hR
      refine List.mem_map.2 ⟨P, hP, ?_⟩
      have hl := hs.2 P hP
      simp only [evPlace, ev_drop p q b x y _ (Nat.le_of_ble_eq_true hl.1),
        ev_drop p q b x y _ (Nat.le_of_ble_eq_true hl.2)]
    · intro c hc
      rw [List.mem_singleton.1 hc]
      refine ⟨_, List.mem_cons_self, fun f hfm => ?_⟩
      rw [ev_drop p q b x y f (Nat.le_of_ble_eq_true (hs.1 f hfm))]
      exact hz f hfm

/-- Not in the zone. -/
def outClause (z : Zone) : Clause := z.1.map fun f => [lt f []]

/-- If the zones cover the region, one of them can be used. -/
theorem pick {region : List Clause} {Z : List Zone} (h : Refuted' (region ++ Z.map outClause))
    (vs : List Int) (hr : ∀ c ∈ region, Holds (1 :: vs) c) :
    ∃ z ∈ Z, AllNonneg (1 :: vs) z.1 := by
  refine Classical.byContradiction fun hn => ?_
  refine h.sound vs ?_
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact hr c hc
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
    refine Classical.byContradiction fun ho => hn ⟨z, hz, fun f hf => ?_⟩
    refine Classical.byContradiction fun hneg => ho ⟨[lt f []], List.mem_map.2 ⟨f, hf, rfl⟩, ?_⟩
    intro g hg
    rw [List.mem_singleton.1 hg, ev_lt, ev_nil]; omega

end Jam
