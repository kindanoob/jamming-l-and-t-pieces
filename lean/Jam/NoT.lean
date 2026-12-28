import Jam.Cert.CertT12
import Jam.Cert.CertT3_000
import Jam.Cert.CertT3_001
import Jam.Cert.CertT3_002
import Jam.Cert.CertT3_003
import Jam.Cert.CertT3_011
import Jam.Cert.CertT3_012
import Jam.Cert.CertT3_013
import Jam.Cert.CertT3_022
import Jam.Cert.CertT3_023
import Jam.Cert.CertT3_033
import Jam.Cert.CertT3_111
import Jam.Cert.CertT3_112
import Jam.Cert.CertT3_113
import Jam.Cert.CertT3_122
import Jam.Cert.CertT3_123
import Jam.Cert.CertT3_133
import Jam.Cert.CertT3_222
import Jam.Cert.CertT3_223
import Jam.Cert.CertT3_233
import Jam.Cert.CertT3_333
/-! # T pieces: all lower bound certificates together. Written by a program. -/
set_option maxRecDepth 100000
namespace Jam
/-- A jam with one, two or three pieces is impossible where the formula says so. -/
theorem noT1 (r0 : Nat) (h : r0 < 4) :
    ∃ pts, NoJam pT vA vB regT1 [at0 r0] pts := by
  have c0 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
  rcases c0 with rfl | rfl | rfl | rfl
  · exact ⟨_, okT1_0⟩
  · exact ⟨_, okT1_1⟩
  · exact ⟨_, okT1_2⟩
  · exact ⟨_, okT1_3⟩
theorem noT2 (r0 r1 : Nat) (h0 : r0 ≤ r1) (h : r1 < 4) :
    ∃ pts, NoJam pT vA vB regT2 [at0 r0, at1 r1] pts := by
  have c0 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
  have c1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3 := by omega
  rcases c0 with rfl | rfl | rfl | rfl <;> rcases c1 with rfl | rfl | rfl | rfl
  · exact ⟨_, okT2_00⟩
  · exact ⟨_, okT2_01⟩
  · exact ⟨_, okT2_02⟩
  · exact ⟨_, okT2_03⟩
  · omega
  · exact ⟨_, okT2_11⟩
  · exact ⟨_, okT2_12⟩
  · exact ⟨_, okT2_13⟩
  · omega
  · omega
  · exact ⟨_, okT2_22⟩
  · exact ⟨_, okT2_23⟩
  · omega
  · omega
  · omega
  · exact ⟨_, okT2_33⟩
theorem noT3 (r0 r1 r2 : Nat) (h0 : r0 ≤ r1) (h1 : r1 ≤ r2) (h : r2 < 4) :
    ∃ pts, NoJam pT vA vB regT3 [at0 r0, at1 r1, at2 r2] pts := by
  have c0 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
  have c1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3 := by omega
  have c2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 := by omega
  rcases c0 with rfl | rfl | rfl | rfl <;> rcases c1 with rfl | rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl | rfl
  · exact ⟨_, okT3_000⟩
  · exact ⟨_, okT3_001⟩
  · exact ⟨_, okT3_002⟩
  · exact ⟨_, okT3_003⟩
  · omega
  · exact ⟨_, okT3_011⟩
  · exact ⟨_, okT3_012⟩
  · exact ⟨_, okT3_013⟩
  · omega
  · omega
  · exact ⟨_, okT3_022⟩
  · exact ⟨_, okT3_023⟩
  · omega
  · omega
  · omega
  · exact ⟨_, okT3_033⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨_, okT3_111⟩
  · exact ⟨_, okT3_112⟩
  · exact ⟨_, okT3_113⟩
  · omega
  · omega
  · exact ⟨_, okT3_122⟩
  · exact ⟨_, okT3_123⟩
  · omega
  · omega
  · omega
  · exact ⟨_, okT3_133⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨_, okT3_222⟩
  · exact ⟨_, okT3_223⟩
  · omega
  · omega
  · omega
  · exact ⟨_, okT3_233⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨_, okT3_333⟩

end Jam
