import Jam.ArmsRegions
import Jam.ArmsDefs
import Jam.Turn
import Jam.Parts
/-! # Unequal arms: what a certificate against fewer pieces says -/
namespace Jam

/-- The variables are `1, p, q, b, x0, y0, x1, y1, x2, y2`. -/
def aAt0 (r : Nat) : Place Form := (r, [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1])
def aAt1 (r : Nat) : Place Form := (r, [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1])
def aAt2 (r : Nat) : Place Form :=
  (r, [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1])

/-- There is a certificate that the pieces `L` do not jam the board anywhere in `region`. -/
def NoJam' (p q b : Form) (region : List Clause) (L pts : List (Place Form)) : Prop :=
  pts.all (fun Q => Nat.blt Q.1 4) = true ∧ Contra (jamClauses p q b region L pts)

theorem NoJam'.sound {p q b : Form} {region : List Clause} {L pts : List (Place Form)}
    (h : NoJam' p q b region L pts) (vs : List Int)
    (hr : ∀ c ∈ region, Holds (1 :: vs) c)
    (hg : Good (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) (L.map (evPlace (1 :: vs)))) :
    False := h.2 vs (jam_holds h.1 vs hr hg)

theorem holds_append {env : List Int} {C D : List Clause} (h : ∀ c ∈ C, Holds env c)
    (h' : ∀ c ∈ D, Holds env c) : ∀ c ∈ C ++ D, Holds env c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · exact h' c hc

section
variable {p q b : Nat} (vs : List Int)

theorem holds_dom (hpq : p ≤ q) (hq : 1 ≤ q) (hb : 1 ≤ b) :
    ∀ c ∈ aDom, Holds (1 :: (p : Int) :: q :: b :: vs) c := by
  simp [aDom, Holds, AllNonneg, ev]; omega

theorem holds_inTwo (h : ArmsTwo p q b) :
    ∀ c ∈ [inTwo], Holds (1 :: (p : Int) :: q :: b :: vs) c := by
  unfold ArmsTwo at h
  simp [inTwo, Holds, AllNonneg, ev]; omega

theorem holds_outTwo (h : ¬ ArmsTwo p q b) (hq : 1 ≤ q) :
    ∀ c ∈ outTwo, Holds (1 :: (p : Int) :: q :: b :: vs) c := by
  unfold ArmsTwo at h
  simp [outTwo, Holds, AllNonneg, ev]; omega

theorem holds_inThree (h : ArmsThree p q b) :
    Holds (1 :: (p : Int) :: q :: b :: vs) inThree := by
  unfold ArmsThree at h
  simp [inThree, Holds, AllNonneg, ev]
  omega

theorem holds_outThree (h : ¬ ArmsThree p q b) (hq : 1 ≤ q) (hb : 1 ≤ b) :
    ∀ c ∈ outThree, Holds (1 :: (p : Int) :: q :: b :: vs) c := by
  unfold ArmsThree at h
  simp [outThree, Holds, AllNonneg, ev]
  omega
end

end Jam
