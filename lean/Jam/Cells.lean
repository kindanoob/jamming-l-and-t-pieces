import Jam.Defs
import Jam.Lower
/-!
# Sets of cells and placements

The definitions in `Defs` speak about sets of cells. Here they are matched with placements
(orientation and smallest coordinates).
-/
namespace Jam

/-- The common shape of L and T pieces: a bar of `p + q + 1` cells and a stem at column `p`. -/
def shape (p q b : Int) : Cells :=
  fun x y => (0 ≤ x ∧ x ≤ p + q ∧ y = 0) ∨ (x = p ∧ 0 ≤ y ∧ y ≤ b)

theorem lPiece_eq (a b : Nat) : lPiece a b = shape 0 a b := by
  funext x y; apply propext; simp only [lPiece, shape]; omega
theorem tPiece_eq (a b : Nat) : tPiece a b = shape a a b := by
  funext x y; apply propext; simp only [tPiece, shape]; omega

def InBar (c : Bar Int) (x y : Int) : Prop := c.1 ≤ x ∧ x ≤ c.2.1 ∧ c.2.2.1 ≤ y ∧ y ≤ c.2.2.2

/-- The cells of a placement. -/
def cellsOf (p q b : Int) (P : Place Int) : Cells :=
  fun x y => ∃ c ∈ barsAt (· + ·) 0 p q b P, InBar c x y

theorem cells0 (p q b x y : Int) : cellsOf p q b (0, x, y) = fun u v =>
    (x ≤ u ∧ u ≤ p + q + x ∧ v = y) ∨ (u = p + x ∧ y ≤ v ∧ v ≤ b + y) := by
  funext u v; apply propext; simp [cellsOf, barsAt, bars, shift, InBar]; omega
theorem cells1 (p q b x y : Int) : cellsOf p q b (1, x, y) = fun u v =>
    (u = b + x ∧ y ≤ v ∧ v ≤ p + q + y) ∨ (x ≤ u ∧ u ≤ b + x ∧ v = p + y) := by
  funext u v; apply propext; simp [cellsOf, barsAt, bars, shift, InBar]; omega
theorem cells2 (p q b x y : Int) : cellsOf p q b (2, x, y) = fun u v =>
    (x ≤ u ∧ u ≤ p + q + x ∧ v = b + y) ∨ (u = q + x ∧ y ≤ v ∧ v ≤ b + y) := by
  funext u v; apply propext; simp [cellsOf, barsAt, bars, shift, InBar]; omega
theorem cells3 (p q b x y : Int) : cellsOf p q b (3, x, y) = fun u v =>
    (u = x ∧ y ≤ v ∧ v ≤ p + q + y) ∨ (x ≤ u ∧ u ≤ b + x ∧ v = q + y) := by
  funext u v; apply propext; simp [cellsOf, barsAt, bars, shift, InBar]; omega

theorem isCopy_iff (p q b : Int) (S : Cells) :
    IsCopy (shape p q b) S ↔ ∃ P : Place Int, P.1 < 4 ∧ S = cellsOf p q b P := by
  constructor
  · rintro ⟨u, v, rfl | rfl | rfl | rfl⟩
    · refine ⟨(0, u, v), by dsimp only; omega, ?_⟩
      rw [cells0]; funext x y; apply propext; simp only [move, shape]; omega
    · refine ⟨(1, u - b, v), by dsimp only; omega, ?_⟩
      rw [cells1]; funext x y; apply propext; simp only [move, turn, shape]; omega
    · refine ⟨(2, u - p - q, v - b), by dsimp only; omega, ?_⟩
      rw [cells2]; funext x y; apply propext; simp only [move, turn, shape]; omega
    · refine ⟨(3, u, v - p - q), by dsimp only; omega, ?_⟩
      rw [cells3]; funext x y; apply propext; simp only [move, turn, shape]; omega
  · rintro ⟨⟨r, x, y⟩, hr, rfl⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by dsimp only at hr; omega
    rcases this with rfl | rfl | rfl | rfl
    · refine ⟨x, y, Or.inl ?_⟩
      rw [cells0]; funext u v; apply propext; simp only [move, shape]; omega
    · refine ⟨x + b, y, Or.inr (Or.inl ?_)⟩
      rw [cells1]; funext u v; apply propext; simp only [move, turn, shape]; omega
    · refine ⟨x + p + q, y + b, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [cells2]; funext u v; apply propext; simp only [move, turn, shape]; omega
    · refine ⟨x, y + p + q, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [cells3]; funext u v; apply propext; simp only [move, turn, shape]; omega

theorem onBoard_iff {p q b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) {n : Nat}
    (hn : (n : Int) = p + q + b + 1) {P : Place Int} (hP : P.1 < 4) :
    OnBoard n (cellsOf p q b P) ↔ Fits p q b P := by
  obtain ⟨r, x, y⟩ := P
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by dsimp only at hP; omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [cells0]; simp only [OnBoard, Fits, wd, ht]
    constructor
    · intro h
      have h1 := h x y (by omega)
      have h2 := h (p + q + x) y (by omega)
      have h3 := h (p + x) (b + y) (by omega)
      simp; omega
    · intro h u v; simp at h; omega
  · rw [cells1]; simp only [OnBoard, Fits, wd, ht]
    constructor
    · intro h
      have h1 := h (b + x) y (by omega)
      have h2 := h (b + x) (p + q + y) (by omega)
      have h3 := h x (p + y) (by omega)
      simp; omega
    · intro h u v; simp at h; omega
  · rw [cells2]; simp only [OnBoard, Fits, wd, ht]
    constructor
    · intro h
      have h1 := h x (b + y) (by omega)
      have h2 := h (p + q + x) (b + y) (by omega)
      have h3 := h (q + x) y (by omega)
      simp; omega
    · intro h u v; simp at h; omega
  · rw [cells3]; simp only [OnBoard, Fits, wd, ht]
    constructor
    · intro h
      have h1 := h x y (by omega)
      have h2 := h x (p + q + y) (by omega)
      have h3 := h (b + x) (q + y) (by omega)
      simp; omega
    · intro h u v; simp at h; omega

theorem bar_nonempty {p q b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) {P : Place Int} :
    ∀ c ∈ barsAt (· + ·) 0 p q b P, c.1 ≤ c.2.1 ∧ c.2.2.1 ≤ c.2.2.2 := by
  obtain ⟨r, x, y⟩ := P
  unfold barsAt bars
  dsimp only
  split <;> simp [shift] <;> omega

theorem meet_iff {p q b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) (P Q : Place Int) :
    Meet (cellsOf p q b P) (cellsOf p q b Q) ↔ Hits p q b P Q := by
  constructor
  · rintro ⟨x, y, ⟨c, hc, h1⟩, d, hd, h2⟩
    refine ⟨c, hc, d, hd, ?_⟩
    simp only [InBar, hit] at *; omega
  · rintro ⟨c, hc, d, hd, h⟩
    have h1 := bar_nonempty hp hq hb c hc
    have h2 := bar_nonempty hp hq hb d hd
    refine ⟨max c.1 d.1, max c.2.2.1 d.2.2.1, ⟨c, hc, ?_⟩, d, hd, ?_⟩ <;>
      simp only [InBar, hit] at * <;> omega

theorem jams_of_good {p q b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) {n : Nat}
    (hn : (n : Int) = p + q + b + 1) {L : List (Place Int)} (h : Good p q b L) :
    Jams n (shape p q b) (L.map (cellsOf p q b)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hS
    exact ⟨(isCopy_iff p q b _).2 ⟨P, (h1 P hP).1, rfl⟩,
      (onBoard_iff hp hq hb hn (h1 P hP).1).2 (h1 P hP).2⟩
  · refine List.pairwise_map.2 (h2.imp ?_)
    intro P Q h hm; exact h ((meet_iff hp hq hb P Q).1 hm)
  · intro S hS hon
    obtain ⟨Q, hQ, rfl⟩ := (isCopy_iff p q b _).1 hS
    obtain ⟨P, hP, hh⟩ := h3 Q hQ ((onBoard_iff hp hq hb hn hQ).1 hon)
    exact ⟨_, List.mem_map.2 ⟨P, hP, rfl⟩, (meet_iff hp hq hb P Q).2 hh⟩

theorem exists_places {p q b : Int} : ∀ (L : List Cells), (∀ S ∈ L, IsCopy (shape p q b) S) →
    ∃ M : List (Place Int), L = M.map (cellsOf p q b) ∧ ∀ P ∈ M, P.1 < 4
  | [], _ => ⟨[], rfl, by intro P hP; cases hP⟩
  | S :: L, h => by
    obtain ⟨M, hM, h4⟩ := exists_places L (fun S hS => h S (List.mem_cons_of_mem _ hS))
    obtain ⟨P, hP, rfl⟩ := (isCopy_iff p q b _).1 (h S List.mem_cons_self)
    refine ⟨P :: M, by rw [hM, List.map_cons], ?_⟩
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact hP
    · exact h4 Q hQ

theorem good_of_jams {p q b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) {n : Nat}
    (hn : (n : Int) = p + q + b + 1) {L : List Cells} (h : Jams n (shape p q b) L) :
    ∃ M, Good p q b M ∧ M.length = L.length := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨M, rfl, h4⟩ := exists_places L (fun S hS => (h1 S hS).1)
  refine ⟨M, ⟨?_, ?_, ?_⟩, by rw [List.length_map]⟩
  · intro P hP
    exact ⟨h4 P hP, (onBoard_iff hp hq hb hn (h4 P hP)).1 (h1 _ (List.mem_map.2 ⟨P, hP, rfl⟩)).2⟩
  · refine (List.pairwise_map.1 h2).imp ?_
    intro P Q h hm; exact h ((meet_iff hp hq hb P Q).2 hm)
  · intro Q hQ hf
    obtain ⟨S, hS, hm⟩ := h3 (cellsOf p q b Q) ((isCopy_iff p q b _).2 ⟨Q, hQ, rfl⟩)
      ((onBoard_iff hp hq hb hn hQ).2 hf)
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hS
    exact ⟨P, hP, (meet_iff hp hq hb P Q).1 hm⟩

/-- It is enough to work with placements. -/
theorem isJamNumber_of {p q b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) {n k : Nat}
    (hn : (n : Int) = p + q + b + 1) (hu : ∃ M, Good p q b M ∧ M.length = k)
    (hl : ∀ M, Good p q b M → k ≤ M.length) : IsJamNumber n (shape p q b) k := by
  constructor
  · obtain ⟨M, hM, hk⟩ := hu
    exact ⟨_, jams_of_good hp hq hb hn hM, by rw [List.length_map, hk]⟩
  · intro L hL
    obtain ⟨M, hM, hk⟩ := good_of_jams hp hq hb hn hL
    rw [← hk]; exact hl M hM

end Jam
