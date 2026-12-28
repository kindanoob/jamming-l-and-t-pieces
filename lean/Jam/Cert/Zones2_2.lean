import Jam.ArmsRegions
import Jam.Upper
/-! # Unequal arms: zones, layouts and their certificates. Written by programs/arms/upper.py. -/
set_option maxRecDepth 100000
namespace Jam

def zone2_20 : Zone := ([[-1, 1, 0, -1], [0, -1, 1], [1, -1, -1, 3], [1, -1, 0, 1], [1, 2, -1, -1]],
  [(0, [], [0, 0, 0, 1]), (2, [0, 0, 0, 1], [0, 1, 1, -1])])
theorem bad2_20 : Refuted' [[zone2_20.1], badClause aP aQ aB zone2_20.2] :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
  [[.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x1000000000100000000010000000000, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0xfffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x10000000000ffffffffff0000000000, .negSucc 0x10000000000fffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000000]]],
  [
  0x4000000000001000100000000000100030001000200020001000400040000000000010003000100020001000100020004000000000001000300010002000200010004000400000000000100030001000200010001000200040000000000010003000100020001000100020004000000000001000100000001000100000001,
  0x30001000100010005000200040002000400000003000100050001000400020003000000030001000500010004000200030000000300010006000100050002000400040004000000000001000300010002000100010002],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_20_0 : Refuted' (freeClauses aP aQ aB [[zone2_20.1]] zone2_20.2 (newAt 0)) :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xfffffffffeffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]]],
  [
  0x7000300050000000700010001000100000001000400010008000100070002000600030005000000010001000200010004000100060001000300000001000100040001000000010004000100070001000600010005000300050000000100010002000100040001000600010005000100040000000100010003000100000001,
  0x10001000400010002000000010001000000010001000100020000000000010005000100090001000300000000000100040001000200000000000100010001000700010003000000000001000300010009000100080002],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_20_1 : Refuted' (freeClauses aP aQ aB [[zone2_20.1]] zone2_20.2 (newAt 1)) :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0x10000000000fffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x5000000010001000300010004000100020000000100010000000100040001000700010006000100050002000500000001000100000001000200010002000000000001000400010008000100070002000600040005000000000001000100010002000000000001000300010002000000060001000100010002000100000001,
  0x1000100040001000700010006000200050004],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_20_2 : Refuted' (freeClauses aP aQ aB [[zone2_20.1]] zone2_20.2 (newAt 2)) :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]]],
  [
  0x7000100010001000500010000000100040001000800010007000200060003000500000001000100020001000400010006000100030000000100010003000100000001000400010007000200060003000500060005000000010001000200010004000100070001000600020005000400050000000100010002000100000001,
  0x100010000000100070001000b0001000300000000000100010001000200000000000100060001000d0001000300000000000100040001000b0001000a0002000900030005000000080001000000010004000100020000000000010005000100080001000300000000000100030001000a0001000900010008000300050000,
  0x20000000100010000000100010001000200000000000100020001000200000000000100050001000a00010003000000000001000400010002000000000001000100010009000100080001000400000000000100030001000a0001000900010008000300050000000700010001000100000001000400010008000100030000,
  0x1000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_20_3 : Refuted' (freeClauses aP aQ aB [[zone2_20.1]] zone2_20.2 (newAt 3)) :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xfffffffffeffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x100010004000100070001000600020005000400050000000100010003000100040001000200000001000100000001000400010002000000010001000200010004000100020000000100010002000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_20 : ZoneOK zone2_20 :=
  ⟨by decide +kernel, bad2_20, four free2_20_0 free2_20_1 free2_20_2 free2_20_3⟩

def zone2_21 : Zone := ([[-2, 0, 0, 1], [0, -1, 1, -1], [0, 0, -1, 1], [1, 2, 1, -1]],
  [(0, [-1, -2, 0, 1], []), (0, [0, -1, 0, 1], [0, 0, 1])])
theorem bad2_21 : Refuted' [[zone2_21.1], badClause aP aQ aB zone2_21.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffffffffffffffffffffffe, .negSucc 0xffffffffff0000000000ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffffffffffffdffffffffff], [.negSucc 0x0], [.negSucc 0x20000000001], [.negSucc 0x100000000010000000000], [.negSucc 0xffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000], [.negSucc 0x10000000000], [.negSucc 0x10000000000], [.ofNat 0x100000000020000000001, .ofNat 0xffffffffffffffffffff, .ofNat 0x100000000000000000000, .negSucc 0xffffffffffffffffffff], [.ofNat 0x20000000001, .ofNat 0xfffffffffeffffffffff, .ofNat 0x1000000000100000000000000000000, .negSucc 0xffffffffffffffffffff], [.ofNat 0x100000000010000000001, .negSucc 0x0, .ofNat 0x100000000000000000000, .ofNat 0xffffffffff00000000000000000000], [.ofNat 0x10000000001, .negSucc 0x10000000000, .ofNat 0x1000000000100000000000000000000, .ofNat 0xffffffffff00000000000000000000]]],
  [
  0x200040001000300010003000000000003000400010002000200010003000400000000000100030001000200010001000100040000000000030004000200020001000100030004000000000001000400010003000100030000000000010001000000000001000300020002000200010001000400000001000100000001,
  0x100020007000100060001000300000001000100010000000300020000000100050002000400020004000000030001000100010002000000000002000400010003000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_21_0 : Refuted' (freeClauses aP aQ aB [[zone2_21.1]] zone2_21.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffffffffffffffffffffffe, .negSucc 0xffffffffff0000000000ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0xffffffffff000000000100000000030000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000020000000000], [.negSucc 0xffffffffff000000000000000000030000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000100000000020000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000020000000000], [.negSucc 0xffffffffff000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x1000500010009000100080001000400000000000200010002000a0001000900010004000000000001000400010008000100070001000400000007000100040001000100010000000200040002000800030007000100040000000100010002000100040001000600010005000100040000000100010002000100000001,
  0x1000100040001000200000001000100000001000200010002000000000001000400010008000200070001000400000000000100010001000900010003000000000001000600010009000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_21_1 : Refuted' (freeClauses aP aQ aB [[zone2_21.1]] zone2_21.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffffffffffffffffffffffe, .negSucc 0xffffffffff0000000000ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffffffffffffff00000000010000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0x10000000000000000000000000000000000000000ffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0x10000000000000000000000000000010000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000000]]],
  [
  0x100040001000800010007000100040000000100010000000200030001000200020005000100040000000000020004000200030001000500010007000200050000000000020003000100050003000700020006000200050000000000010003000100080001000700010004000000060001000100010002000100000001,
  0x1000300040003000800020006000100050003000500000001000100000002000500020009000100080001000400000000000300040003000900010007000200040000000000020001000200090001000800010004000000000001000300010008000100070001000400000006000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_21_2 : Refuted' (freeClauses aP aQ aB [[zone2_21.1]] zone2_21.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffffffffffffffffffffffe, .negSucc 0xffffffffff0000000000ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0xffffffffff000000000100000000030000000001], [.ofNat 0x100000000000000000000ffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000100000000020000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000100000000020000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000100000000010000000000], [.negSucc 0xffffffffff000000000100000000010000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0x100000000000000000000fffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x100030001000200000007000100010001000000010004000100080001000300000001000100000001000200010008000100030000000000010004000100080001000700010004000000000003000500030009000100070002000600030005000000000001000300010002000000070001000100010003000100000001,
  0x10001000400010005000100030000000100010000000100050001000800010003000000000001000400010008000100070001000400000000000300010003000900020007000100040000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_21_3 : Refuted' (freeClauses aP aQ aB [[zone2_21.1]] zone2_21.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffffffffffffffffffffffe, .negSucc 0xffffffffff0000000000ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0xffffffffff000000000000000000020000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0x1000000000000000000000000000000ffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]]],
  [
  0x9000100010001000000020004000200080001000700010004000000010001000000020002000200090001000800010004000000000003000400030003000100050001000700020005000000000001000500010002000000000001000300010008000100070001000600010005000000060001000100010005000100000001,
  0x100030004000300080001000600020005000300050000000100010000000100020001000200000000000100040001000200000000000100010001000200000000000100030001000800020007000100040000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_21 : ZoneOK zone2_21 :=
  ⟨by decide +kernel, bad2_21, four free2_21_0 free2_21_1 free2_21_2 free2_21_3⟩

def zone2_22 : Zone := ([[-2, -1, 1], [-1, 1, 1, -1], [0, 0, -1, 1], [0, 0, 1, -1], [1, -1, -1, 1]],
  [(0, [], [0, 0, 0, 1]), (2, [0, 0, 0, 1], [0, 1, 1, -1])])
theorem bad2_22 : Refuted' [[zone2_22.1], badClause aP aQ aB zone2_22.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xfffffffffeffffffffff0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .ofNat 0xfffffffffeffffffffff0000000001]],
  [[.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x1000000000100000000010000000000, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0xfffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x10000000000ffffffffff0000000000, .negSucc 0x10000000000fffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000000]]],
  [
  0x100030002000200010001000100040000000000010001000000000001000200010002000000000001000300020002000100010001000400000000000100020001000200000000000100030002000200010001000100040000000000010003000200020001000100010004000000000001000100000001000100000001,
  0x10001000600020005000100040002000400000001000100060001000400010003000000010001000600010004000100030000000300010005000100020000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_22_0 : Refuted' (freeClauses aP aQ aB [[zone2_22.1]] zone2_22.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xfffffffffeffffffffff0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .ofNat 0xfffffffffeffffffffff0000000001]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xfffffffffeffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]]],
  [
  0x100050001000a00010003000000000001000400010002000000000001000100010007000100030000000000010003000100080002000700020006000100050000000600010001000100000001000400010007000100060001000400000001000100020001000400010008000100030000000100010003000100000001,
  0x10001000400010002000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_22_1 : Refuted' (freeClauses aP aQ aB [[zone2_22.1]] zone2_22.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xfffffffffeffffffffff0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .ofNat 0xfffffffffeffffffffff0000000001]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0x10000000000fffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x4000100060001000300000001000100030001000400010002000000010001000000010004000100070002000600010005000100050000000100010000000100020001000200000000000100040001000700010003000000000001000100010002000000000001000300010002000000060001000100010002000100000001,
  0x10001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_22_2 : Refuted' (freeClauses aP aQ aB [[zone2_22.1]] zone2_22.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xfffffffffeffffffffff0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .ofNat 0xfffffffffeffffffffff0000000001]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]]],
  [
  0x6000100030000000300010004000100020000000100010000000100040001000900010003000000010001000200010004000100080001000700010004000000010001000700010000000100040001000700020006000200050001000500000001000100020001000400010006000100030000000100010002000100000001,
  0x100010004000100020000000100010000000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_22_3 : Refuted' (freeClauses aP aQ aB [[zone2_22.1]] zone2_22.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xfffffffffeffffffffff0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .ofNat 0xfffffffffeffffffffff0000000001]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xfffffffffeffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x10001000400010006000100030000000100010003000100040001000200000001000100000001000400010002000000010001000200010004000100020000000100010002000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_22 : ZoneOK zone2_22 :=
  ⟨by decide +kernel, bad2_22, four free2_22_0 free2_22_1 free2_22_2 free2_22_3⟩

def zone2_23 : Zone := ([[-2, -1, 1], [-1, 1, 0, -1], [1, -1, -1, 3], [1, -1, 0, 1]],
  [(0, [], [0, 0, 0, 1]), (2, [0, 0, 0, 1], [0, 1, 1, -1])])
theorem bad2_23 : Refuted' [[zone2_23.1], badClause aP aQ aB zone2_23.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001]],
  [[.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x1000000000100000000010000000000, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0xfffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x10000000000ffffffffff0000000000, .negSucc 0x10000000000fffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000000]]],
  [
  0x4000000000001000100000000000100030001000200040001000200040000000000010003000100020002000100010004000000000001000300010002000400010002000400000000000100030001000200020001000100040000000000010003000100020002000100010004000000000001000100000001000100000001,
  0x30001000100010005000200040002000400000003000100050002000400010003000000030001000500020004000100030000000300010006000100050004000400020004000000000001000300010002000200010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_23_0 : Refuted' (freeClauses aP aQ aB [[zone2_23.1]] zone2_23.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xfffffffffeffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]]],
  [
  0x7000200050000000700010001000100000001000400010008000100070003000600020005000000010001000200010004000100070001000300000001000100040001000000010004000100070001000600030005000100050000000100010002000100040001000600010005000100040000000100010003000100000001,
  0x10001000400010002000000010001000000010001000100020000000000010005000100090001000300000000000100040001000200000000000100010001000800010003000000000001000300010009000100080003],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_23_1 : Refuted' (freeClauses aP aQ aB [[zone2_23.1]] zone2_23.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0x10000000000fffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x5000000010001000300010004000100020000000100010000000100040001000700010006000200050001000500000001000100000001000200010002000000000001000400010008000100070004000600020005000000000001000100010002000000000001000300010002000000060001000100010002000100000001,
  0x1000100040001000700010006000400050002],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_23_2 : Refuted' (freeClauses aP aQ aB [[zone2_23.1]] zone2_23.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]]],
  [
  0x5000000010001000800010000000100040001000800010007000300060002000500000001000100020001000400010007000100030000000100010003000100000001000400010007000200060006000500030005000000010001000200010004000100070001000600040005000200050000000100010002000100000001,
  0x10001000500010003000000000001000500010002000000000001000400010002000000000001000100010009000100080001000400000000000100030001000a0001000900030008000100050000000700010001000100000001000400010008000100030000000100010002000100040001000900010008000300070002,
  0x1000100040001000200000001000100000001000100010002000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_23_3 : Refuted' (freeClauses aP aQ aB [[zone2_23.1]] zone2_23.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .ofNat 0xffffffffffffffffffff0000000001]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xfffffffffeffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x100010004000100070001000600040005000200050000000100010003000100040001000200000001000100000001000400010002000000010001000200010004000100020000000100010002000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_23 : ZoneOK zone2_23 :=
  ⟨by decide +kernel, bad2_23, four free2_23_0 free2_23_1 free2_23_2 free2_23_3⟩

def zone2_24 : Zone := ([[-1, -3, 1], [-1, 2, 1, -1], [0, 0, -1, 1], [0, 0, 1, -1], [1, 4, 0, -1]],
  [(0, [-1, -3, 0, 1], [0, 0, 0, 1]), (2, [0, -1, 0, 1], [0, 1])])
theorem bad2_24 : Refuted' [[zone2_24.1], badClause aP aQ aB zone2_24.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffcffffffffff, .negSucc 0xfffffffffefffffffffe0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffbfffffffffe]],
  [[.negSucc 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x30000000001], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000], [.negSucc 0x10000000000], [.negSucc 0x100000000000000000000], [.ofNat 0x100000000030000000001, .ofNat 0xfffffffffeffffffffff, .ofNat 0x10000000000, .negSucc 0xffffffffff], [.ofNat 0x100000000020000000001, .negSucc 0x10000000000, .ofNat 0x10000000000, .ofNat 0xffffffffffffffffffff0000000000], [.ofNat 0x100000000020000000001, .negSucc 0x10000000000, .ofNat 0x10000000000, .ofNat 0xffffffffffffffffffff0000000000], [.ofNat 0x100000000010000000001, .negSucc 0x100000000010000000000, .ofNat 0x10000000000, .ofNat 0x1ffffffffffffffffffff0000000000]]],
  [
  0x200030001000200010003000000000002000300010002000100030000000000010003000200020001000100010004000000000002000400010002000100030000000000020003000300020003000300000000000200030005000200030001000200040000000000010003000100010001000300000001000100000001,
  0x1000100060002000500020004000100040000000200010001000100020000000200010001000100020000000300020006000100050001000300000000000200030003000200030001000200040000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_24_0 : Refuted' (freeClauses aP aQ aB [[zone2_24.1]] zone2_24.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffcffffffffff, .negSucc 0xfffffffffefffffffffe0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffbfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000020000000000], [.negSucc 0xffffffffff000000000100000000040000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000030000000000], [.negSucc 0xffffffffff000000000000000000040000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000020000000000], [.negSucc 0xffffffffff000000000100000000030000000001], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000030000000000], [.negSucc 0xffffffffff000000000000000000030000000001], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000001ffffffffff], [.negSucc 0xfffffffffeffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x9000300070001000500000000000100050001000900010003000000000001000100010002000000000001000500020004000100060002000900020007000100060000000700010004000100010001000000010004000100090001000300000001000100020001000400010005000100030000000100010003000100000001,
  0x10001000400010002000000010001000000010005000100020000000000010004000300050002000800040006000100050000000000010004000300010001000500030008000200050000000000010005000200060003],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_24_1 : Refuted' (freeClauses aP aQ aB [[zone2_24.1]] zone2_24.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffcffffffffff, .negSucc 0xfffffffffefffffffffe0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffbfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffffffffffffff00000000020000000000], [.negSucc 0x10000000000000000000000000000030000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000020000000000], [.negSucc 0x10000000000000000000000000000030000000001], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0x10000000000000000000000000000020000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xffffffffff000000000000000000020000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffe00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]]],
  [
  0x200040002000800010007000100040000000000010005000100080001000700010006000100050000000000010003000100020000000000010005000100020000000000010001000200040001000300000000000100010001000400020009000100070001000500000009000100060001000100010002000100000001,
  0x1000200040002000800010006000100040000000100010003000100040001000200000001000100000002000400020007000300060003000400000001000100000001000200010009000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_24_2 : Refuted' (freeClauses aP aQ aB [[zone2_24.1]] zone2_24.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffcffffffffff, .negSucc 0xfffffffffefffffffffe0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffbfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000020000000000], [.negSucc 0xffffffffff000000000100000000040000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000020000000000], [.negSucc 0xffffffffff000000000100000000030000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000020000000000], [.negSucc 0xffffffffff000000000100000000030000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000100000000020000000000], [.negSucc 0xffffffffff000000000100000000020000000001], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x5000000080001000300010000000100040001000800010003000000000002000100020009000100070001000400000000000100030001000200000007000100010001000000010004000100070001000600020004000000010001000200020004000200070001000600010005000200050000000100010002000100000001,
  0x1000300010002000000000001000100030006000200090001000700010005000000000001000100030002000100060003000a000100050000000000010002000200070003000a000100080001000500000000000100020001000200000000000100010001000200000000000100020002000500010007000200080001,
  0x10001000400010002000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_24_3 : Refuted' (freeClauses aP aQ aB [[zone2_24.1]] zone2_24.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffcffffffffff, .negSucc 0xfffffffffefffffffffe0000000000, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffbfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000020000000000], [.negSucc 0xffffffffff000000000000000000030000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000020000000000], [.negSucc 0x10000000000000000000000000000030000000001], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000020000000000], [.negSucc 0xffffffffff000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xffffffffff000000000000000000020000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xfffffffffeffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000ffffffffff0000000000]]],
  [
  0x300010004000100020000000100010000000100020001000900010003000000000001000400010008000100030000000000010001000300050002000a000200040000000000010001000100050002000a00010004000000050001000100010002000100040001000700010005000100040000000100010002000100000001,
  0x100020004000200080001000600010004000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_24 : ZoneOK zone2_24 :=
  ⟨by decide +kernel, bad2_24, four free2_24_0 free2_24_1 free2_24_2 free2_24_3⟩

def zone2_25 : Zone := ([[-1, 0, 0, 1], [-1, 1, 1, -2], [0, -1], [1, -1, -1, 2], [1, 2, 0, -1]],
  [(0, [], [0, 0, 0, 1]), (2, [0, 0, 0, 1], [0, 1, 1, -1])])
theorem bad2_25 : Refuted' [[zone2_25.1], badClause aP aQ aB zone2_25.2] :=
  ⟨[], [
  [[.ofNat 0xffffffffffffffffffffffffffffff, .negSucc 0x1fffffffffeffffffffff0000000000, .negSucc 0xffffffffff, .ofNat 0x1fffffffffeffffffffff0000000001, .negSucc 0xfffffffffffffffffffdfffffffffe]],
  [[.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x1000000000100000000010000000000, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0xfffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x10000000000ffffffffff0000000000, .negSucc 0x10000000000fffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000000]]],
  [
  0x5000100020000000300010005000100040001000300000000000100010001000200000000000100010000000000010002000100010001000300000000000100010001000200000000000100020001000100010003000000000001000100010002000000000001000100010002000000000001000100000001000100000001,
  0x100010006000200050001000400030004000000030001000500010002000000030001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_25_0 : Refuted' (freeClauses aP aQ aB [[zone2_25.1]] zone2_25.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xffffffffffffffffffffffffffffff, .negSucc 0x1fffffffffeffffffffff0000000000, .negSucc 0xffffffffff, .ofNat 0x1fffffffffeffffffffff0000000001, .negSucc 0xfffffffffffffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xfffffffffeffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]]],
  [
  0x300000000000100040001000200000000000100050001000b000100030000000000010003000100090001000800010007000200050000000700010001000100040001000000020004000200090001000500010004000000010001000200010004000100070001000600010005000100050000000100010003000100000001,
  0x100010001000200000000000100050001000a000100030000000000010004000100020000000000010001000100080001000700010004000000000001000300010008000100070002000400000006000100010001000000010004000100080001000700010006000200050000000100010000000100060001000a0001,
  0x10001000400010002000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_25_1 : Refuted' (freeClauses aP aQ aB [[zone2_25.1]] zone2_25.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xffffffffffffffffffffffffffffff, .negSucc 0x1fffffffffeffffffffff0000000000, .negSucc 0xffffffffff, .ofNat 0x1fffffffffeffffffffff0000000001, .negSucc 0xfffffffffffffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0x10000000000fffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x4000100060001000500010004000000010001000300010004000100020000000100010000000100040001000500010003000000010001000000010002000100020000000000010004000100070001000600010004000000000001000100010002000000000001000300010002000000060001000100010002000100000001,
  0x10001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_25_2 : Refuted' (freeClauses aP aQ aB [[zone2_25.1]] zone2_25.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xffffffffffffffffffffffffffffff, .negSucc 0x1fffffffffeffffffffff0000000000, .negSucc 0xffffffffff, .ofNat 0x1fffffffffeffffffffff0000000001, .negSucc 0xfffffffffffffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001fffffffffeffffffffff0000000000]]],
  [
  0x100060001000a0001000300000000000100040001000200000000000100050001000b000100090001000400000000000100030001000200000009000100010001000300010000000100040001000600010005000200040000000100010002000100040001000600010005000100040000000100010002000100000001,
  0x100010001000200000000000100010001000600010003000000030001000400010002000000010001000000010004000100090001000800010007000100050000000100010002000200040002000b00010007000100040000000100010007000100000001000400010008000100070001000600020005000000010001,
  0x10001000400010002000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_25_3 : Refuted' (freeClauses aP aQ aB [[zone2_25.1]] zone2_25.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xffffffffffffffffffffffffffffff, .negSucc 0x1fffffffffeffffffffff0000000000, .negSucc 0xffffffffff, .ofNat 0x1fffffffffeffffffffff0000000001, .negSucc 0xfffffffffffffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000001000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xfffffffffeffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x1000100040001000600010005000100040000000100010003000100040001000200000001000100000001000400010002000000010001000200010004000100020000000100010002000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_25 : ZoneOK zone2_25 :=
  ⟨by decide +kernel, bad2_25, four free2_25_0 free2_25_1 free2_25_2 free2_25_3⟩

def zone2_26 : Zone := ([[-1, -1, -1, 1], [0, -1, 1], [0, 1, -1], [0, 1, 2, -1], [1, 1, 1, -1]],
  [(0, [-1, -1, -1, 1], [0, 1, 1]), (0, [0, 0, 0, 1], [0, 1, 1])])
theorem bad2_26 : Refuted' [[zone2_26.1], badClause aP aQ aB zone2_26.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffeffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff, .negSucc 0xfffffffffdfffffffffeffffffffff, .negSucc 0xfffffffffefffffffffefffffffffe]],
  [[.negSucc 0xfffffffffefffffffffeffffffffff], [.negSucc 0x100000000010000000000], [.negSucc 0x100000000010000000001], [.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x100000000010000000000], [.negSucc 0x0], [.negSucc 0x0], [.ofNat 0x200000000020000000001, .negSucc 0x0, .ofNat 0x0, .ofNat 0x0], [.ofNat 0x100000000020000000001, .negSucc 0x10000000000, .ofNat 0x1000000000000000000000000000000, .ofNat 0x0], [.ofNat 0x200000000010000000001, .negSucc 0x100000000000000000000, .ofNat 0x0, .ofNat 0x1000000000000000000000000000000], [.ofNat 0x100000000010000000001, .negSucc 0x100000000010000000000, .ofNat 0x1000000000000000000000000000000, .ofNat 0x1000000000000000000000000000000]]],
  [
  0x1000000000001000100000000000100010000000000010004000200030001000100020004000000000001000400020003000100010003000400000000000100010000000000010004000200030001000100020004000000000001000400020003000100010002000400000000000100010001000200000001000100000001,
  0x10001000700020006000100040002000400000003000100010002000800010005000100040000000200010001000200080001000600010004000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_26_0 : Refuted' (freeClauses aP aQ aB [[zone2_26.1]] zone2_26.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffeffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff, .negSucc 0xfffffffffdfffffffffeffffffffff, .negSucc 0xfffffffffefffffffffefffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xffffffffff000000000000000000000000000000], [.negSucc 0xffffffffff000000000200000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000100000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff000000000100000000000000000000], [.negSucc 0xffffffffff000000000200000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff000000000100000000010000000000], [.negSucc 0xffffffffff000000000100000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]]],
  [
  0x1000100030001000400010002000000010001000000010004000100080001000700010004000000010001000100010004000100060001000300000001000100030001000400010002000000010001000000010001000100020000000200010004000100090001000600010004000000010001000700010003000100000001,
  0x10001000400010005000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_26_1 : Refuted' (freeClauses aP aQ aB [[zone2_26.1]] zone2_26.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffeffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff, .negSucc 0xfffffffffdfffffffffeffffffffff, .negSucc 0xfffffffffefffffffffefffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000100000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000000000000000], [.negSucc 0x10000000000000000000100000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0x10000000000000000000100000000000000000000], [.negSucc 0x10000000000000000000100000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000100000000000000000000], [.negSucc 0x10000000000000000000100000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]]],
  [
  0x5000100030001000500000003000100040001000a0001000700010004000000010001000000010001000100030001000300000002000100040001000a000100090001000700020005000000010001000900010005000100000001000400010002000000010001000200010004000100020000000100010006000100000001,
  0x10001000400010002000000010001000000010001000100050001000400010002000100050000000300010004000100090001000600010004000000010001000000010004000100090001000600010004000000010001000000010002000100060001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_26_2 : Refuted' (freeClauses aP aQ aB [[zone2_26.1]] zone2_26.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffeffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff, .negSucc 0xfffffffffdfffffffffeffffffffff, .negSucc 0xfffffffffefffffffffefffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xffffffffff000000000000000000000000000000], [.negSucc 0xffffffffff000000000200000000020000000001], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff000000000100000000000000000000], [.negSucc 0xffffffffff000000000200000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff000000000100000000000000000000], [.negSucc 0xffffffffff000000000200000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff000000000200000000000000000000], [.negSucc 0xffffffffff000000000200000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff0000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]]],
  [
  0x1000100030001000400010002000000010001000000010004000100080001000300000001000100010001000400010006000100030000000100010003000100040001000200000001000100000001000100010002000000020001000400010009000100080001000600010005000000010001000700010003000100000001,
  0x10001000400010005000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_26_3 : Refuted' (freeClauses aP aQ aB [[zone2_26.1]] zone2_26.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffeffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff, .negSucc 0xfffffffffdfffffffffeffffffffff, .negSucc 0xfffffffffefffffffffefffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffff000000000000000000000000000000], [.negSucc 0xffffffffff000000000100000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000000000000000], [.negSucc 0x10000000000000000000100000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffff000000000100000000000000000000], [.negSucc 0xffffffffff000000000100000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000100000000000000000000], [.negSucc 0x10000000000000000000100000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]]],
  [
  0x3000100040001000a000100090001000700010005000000010001000000010001000100030001000300000002000100040001000a0001000900010007000200050000000100010009000100050001000000010004000100090001000300000001000100020001000400010005000100030000000100010002000100000001,
  0x100010004000100020000000100010000000100010001000500010002000100040000000300010004000100090001000800010006000100050000000100010000000100040001000900010006000100040000000100010000000100020001000600010003000100040000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_26 : ZoneOK zone2_26 :=
  ⟨by decide +kernel, bad2_26, four free2_26_0 free2_26_1 free2_26_2 free2_26_3⟩

end Jam
