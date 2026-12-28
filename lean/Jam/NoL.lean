import Jam.Cert.CertL12
import Jam.Cert.CertL3_000
import Jam.Cert.CertL3_001
import Jam.Cert.CertL3_002
import Jam.Cert.CertL3_003
import Jam.Cert.CertL3_011
import Jam.Cert.CertL3_012
import Jam.Cert.CertL3_013
import Jam.Cert.CertL3_022
import Jam.Cert.CertL3_023
import Jam.Cert.CertL3_033
import Jam.Cert.CertL3_111
import Jam.Cert.CertL3_112
import Jam.Cert.CertL3_113
import Jam.Cert.CertL3_122
import Jam.Cert.CertL3_123
import Jam.Cert.CertL3_133
import Jam.Cert.CertL3_222
import Jam.Cert.CertL3_223
import Jam.Cert.CertL3_233
import Jam.Cert.CertL3_333
/-! # L pieces: all lower bound certificates together. Written by a program. -/
set_option maxRecDepth 100000
namespace Jam
/-- A jam with one, two or three pieces is impossible where the formula says so. -/
theorem noL1 (r0 : Nat) (h : r0 < 4) :
    ∃ pts, NoJam pL vA vB regL1 [at0 r0] pts := by
  have c0 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
  rcases c0 with rfl | rfl | rfl | rfl
  · exact ⟨_, okL1_0⟩
  · exact ⟨_, okL1_1⟩
  · exact ⟨_, okL1_2⟩
  · exact ⟨_, okL1_3⟩
theorem noL2 (r0 r1 : Nat) (h0 : r0 ≤ r1) (h : r1 < 4) :
    ∃ pts, NoJam pL vA vB regL2 [at0 r0, at1 r1] pts := by
  have c0 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
  have c1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3 := by omega
  rcases c0 with rfl | rfl | rfl | rfl <;> rcases c1 with rfl | rfl | rfl | rfl
  · exact ⟨_, okL2_00⟩
  · exact ⟨_, okL2_01⟩
  · exact ⟨_, okL2_02⟩
  · exact ⟨_, okL2_03⟩
  · omega
  · exact ⟨_, okL2_11⟩
  · exact ⟨_, okL2_12⟩
  · exact ⟨_, okL2_13⟩
  · omega
  · omega
  · exact ⟨_, okL2_22⟩
  · exact ⟨_, okL2_23⟩
  · omega
  · omega
  · omega
  · exact ⟨_, okL2_33⟩
theorem noL3 (r0 r1 r2 : Nat) (h0 : r0 ≤ r1) (h1 : r1 ≤ r2) (h : r2 < 4) :
    ∃ pts, NoJam pL vA vB regL3 [at0 r0, at1 r1, at2 r2] pts := by
  have c0 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
  have c1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3 := by omega
  have c2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 := by omega
  rcases c0 with rfl | rfl | rfl | rfl <;> rcases c1 with rfl | rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl | rfl
  · exact ⟨_, okL3_000⟩
  · exact ⟨_, okL3_001⟩
  · exact ⟨_, okL3_002⟩
  · exact ⟨_, okL3_003⟩
  · omega
  · exact ⟨_, okL3_011⟩
  · exact ⟨_, okL3_012⟩
  · exact ⟨_, okL3_013⟩
  · omega
  · omega
  · exact ⟨_, okL3_022⟩
  · exact ⟨_, okL3_023⟩
  · omega
  · omega
  · omega
  · exact ⟨_, okL3_033⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨_, okL3_111⟩
  · exact ⟨_, okL3_112⟩
  · exact ⟨_, okL3_113⟩
  · omega
  · omega
  · exact ⟨_, okL3_122⟩
  · exact ⟨_, okL3_123⟩
  · omega
  · omega
  · omega
  · exact ⟨_, okL3_133⟩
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
  · exact ⟨_, okL3_222⟩
  · exact ⟨_, okL3_223⟩
  · omega
  · omega
  · omega
  · exact ⟨_, okL3_233⟩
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
  · exact ⟨_, okL3_333⟩

end Jam
