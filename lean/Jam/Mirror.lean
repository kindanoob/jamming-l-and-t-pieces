import Jam.Turn
/-!
# Reflecting the whole board

Reflection exchanges the two arms. So the shorter arm may be taken as the left one.
-/
namespace Jam

def mir (p q b : Int) (P : Place Int) : Place Int :=
  ((4 - P.1) % 4, p + q + b - P.2.1 - wd (· + ·) p q b P.1, P.2.2)

def mirBar (N : Int) (c : Bar Int) : Bar Int := (N - c.2.1, N - c.1, c.2.2.1, c.2.2.2)

theorem barsAt_mir (p q b : Int) (P : Place Int) (h : P.1 < 4) :
    barsAt (· + ·) 0 q p b (mir p q b P) =
      (barsAt (· + ·) 0 p q b P).map (mirBar (p + q + b)) := by
  obtain ⟨r, x, y⟩ := P
  rcases lt4 h with h | h | h | h <;> dsimp only at h <;> subst h <;>
    simp [barsAt, bars, mir, mirBar, shift, wd] <;> omega

theorem hit_mir (N : Int) (c d : Bar Int) : hit (mirBar N c) (mirBar N d) ↔ hit c d := by
  simp only [hit, mirBar]; omega

theorem hits_mir {p q b : Int} {P Q : Place Int} (hP : P.1 < 4) (hQ : Q.1 < 4) :
    Hits q p b (mir p q b P) (mir p q b Q) ↔ Hits p q b P Q := by
  unfold Hits
  rw [barsAt_mir p q b P hP, barsAt_mir p q b Q hQ]
  constructor
  · rintro ⟨c, hc, d, hd, h⟩
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
    exact ⟨c, hc', d, hd', (hit_mir _ c d).1 h⟩
  · rintro ⟨c, hc, d, hd, h⟩
    exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, _, List.mem_map.2 ⟨d, hd, rfl⟩, (hit_mir _ c d).2 h⟩

theorem fits_mir {p q b : Int} {P : Place Int} (h : P.1 < 4) :
    Fits q p b (mir p q b P) ↔ Fits p q b P := by
  obtain ⟨r, x, y⟩ := P
  rcases lt4 h with h | h | h | h <;> dsimp only at h <;> subst h <;>
    simp [Fits, mir, wd, ht] <;> omega

theorem mir_onto (p q b : Int) (Q : Place Int) (h : Q.1 < 4) :
    ∃ P : Place Int, P.1 < 4 ∧ mir p q b P = Q := by
  refine ⟨mir q p b Q, Nat.mod_lt _ (by decide), ?_⟩
  obtain ⟨r, x, y⟩ := Q
  rcases lt4 h with h | h | h | h <;> dsimp only at h <;> subst h <;>
    simp [mir, wd] <;> omega

theorem Good.mir {p q b : Int} {L : List (Place Int)} (h : Good p q b L) :
    Good q p b (L.map (mir p q b)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨P, hP', rfl⟩ := List.mem_map.1 hP
    exact ⟨Nat.mod_lt _ (by decide), (fits_mir (h1 P hP').1).2 (h1 P hP').2⟩
  · refine List.pairwise_map.2 (h2.imp_of_mem ?_)
    intro P Q hP hQ hn hh
    exact hn ((hits_mir (h1 P hP).1 (h1 Q hQ).1).1 hh)
  · intro Q hQ hf
    obtain ⟨Q, hQ', rfl⟩ := mir_onto p q b Q hQ
    obtain ⟨P, hP, hh⟩ := h3 Q hQ' ((fits_mir hQ').1 hf)
    exact ⟨_, List.mem_map.2 ⟨P, hP, rfl⟩, (hits_mir (h1 P hP).1 hQ').2 hh⟩

end Jam
