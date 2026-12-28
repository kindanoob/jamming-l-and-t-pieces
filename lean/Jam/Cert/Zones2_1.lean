import Jam.ArmsRegions
import Jam.Upper
/-! # Unequal arms: zones, layouts and their certificates. Written by programs/arms/upper.py. -/
set_option maxRecDepth 100000
namespace Jam

def zone2_10 : Zone := ([[-1, -1, 1], [-1, 1, -2, 1], [0, 1, 1, -1], [1, 1, -1]],
  [(0, [0, 0, -1, 1], [-1, 0, 1]), (2, [0, 0, 1], [0, 0, 1])])
theorem bad2_10 : Refuted' [[zone2_10.1], badClause aP aQ aB zone2_10.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xfffffffffe0000000000ffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffe]],
  [[.negSucc 0xffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffff], [.negSucc 0x100000000000000000000], [.negSucc 0x10000000001], [.negSucc 0x100000000000000000000], [.negSucc 0x100000000000000000000], [.negSucc 0xffffffffff00000000000000000000], [.negSucc 0x10000000000], [.negSucc 0xfffffffffcfffffffffeffffffffff, .ofNat 0xffffffffff00000000010000000000, .ofNat 0x1000000000000000000000000000001, .negSucc 0x1000000000000000000000000000000], [.negSucc 0xfffffffffcffffffffffffffffffff, .ofNat 0xfffffffffe00000000010000000000, .ofNat 0x1000000000000000000000000000001, .negSucc 0x0], [.negSucc 0xfffffffffcffffffffffffffffffff, .ofNat 0xfffffffffe00000000010000000000, .ofNat 0x1000000000000000000000000000001, .negSucc 0x0], [.negSucc 0xfffffffffd0000000000ffffffffff, .ofNat 0xfffffffffd00000000010000000000, .ofNat 0x1000000000000000000000000000001, .ofNat 0xffffffffffffffffffffffffffffff]]],
  [
  0x3000000000001000300010002000100010002000400000000000100030001000200010001000200040000000000010003000100020001000100010004000000000001000300010002000100010002000400000000000100030001000200010001000200040000000000010002000100010001000300000001000100000001,
  0x100010006000100040002000300000003000100010000000300010001000000030001000600010005000200040003000400000000000100030001000200010001000100040000000000010002000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_10_0 : Refuted' (freeClauses aP aQ aB [[zone2_10.1]] zone2_10.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xfffffffffe0000000000ffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000ffffffffff], [.negSucc 0xfffffffffffffffffffe00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x2000000030001000400010008000100070002000400000001000100000001000100010005000100040002000300010005000000020001000400010009000100070001000400000001000100070001000400010000000100040001000700010003000000010001000200010004000100020000000100010003000100000001,
  0x1000100040001000600010005000100040000000100010000000100010001000200000003000100040001000700010006000200040000000100010000000100040001000800010006000100040000000100010000000100020001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_10_1 : Refuted' (freeClauses aP aQ aB [[zone2_10.1]] zone2_10.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xfffffffffe0000000000ffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000010000000000], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000001]],
  [[.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0x100000000000000000000000000000000000000010000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000010000000000], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000001]],
  [[.ofNat 0x10000000000fffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000fffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000000]]],
  [
  0x3000000000001000100010002000000000001000500010007000100030000000000010006000100080001000300000000000100040001000700010003000000090001000000010005000100080002000700020006000300050000000000010003000100070001000600010004000000030001000100010002000100000001,
  0x100060001000900010008000100070001000500000000000100050001000700010003000000000001000100010008000200070001000400000000000100040001000700010003000000090001000500010001000100000001000400010007000100060001000500020005000000010001000000010002000100090001,
  0x100010004000100070001000600010005000100050000000100010000000100050001000800010007000100060001000500000000000100040001000600010003000000000001000100010006000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_10_2 : Refuted' (freeClauses aP aQ aB [[zone2_10.1]] zone2_10.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xfffffffffe0000000000ffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000010000000000], [.ofNat 0x100000000000000000000ffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000001fffffffffeffffffffff], [.negSucc 0xffffffffff0000000001ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x4000100080001000700020004000000010001000000010002000100050001000400020003000200050000000200010004000100090001000300000001000100070001000000010001000100040001000300020002000100050000000200010004000100080001000600010004000000010001000800010003000100000001,
  0x1000100000001000400010008000100070001000600010005000000010001000200010004000100080002000700010006000200050000000100010006000100000001000400010007000100050001000400000001000100010001000400010007000100060001000400000001000100000001000100010002000000030001,
  0x10001000400010006000100050001000400000001000100000001000100010002000000000001000600010002000000000001000400010008000100070002000400000000000100010001000200000000000100030001000900010003000000070001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_10_3 : Refuted' (freeClauses aP aQ aB [[zone2_10.1]] zone2_10.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xfffffffffe0000000000ffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0x100000000000000000000000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff0000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0x100000000000000000000000000000000000000010000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xfffffffffffffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]]],
  [
  0x4000100090001000800010007000200050000000000010006000100080001000300000000000100030001000900010008000100070002000500000006000100010001000000010001000100040001000300010002000100050000000200010004000100070001000600010004000000010001000200010005000100000001,
  0x1000100000001000400010007000100060001000400000001000100020001000400010008000100070001000600020005000000010001000700010000000100040001000500010003000000010001000100010004000100080001000700010006000100050000000100010000000100050001000900010003000000000001,
  0x10001000400010002000000010001000000010001000100020000000300010004000100020000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_10 : ZoneOK zone2_10 :=
  ⟨by decide +kernel, bad2_10, four free2_10_0 free2_10_1 free2_10_2 free2_10_3⟩

def zone2_11 : Zone := ([[-2, -1, 1], [0, -1, 0, 1], [0, 1, 0, -1], [1, -1, -1, 3]],
  [(0, [], [0, 0, 0, 1]), (2, [0, 0, 0, 1], [0, 1, 1, -1])])
theorem bad2_11 : Refuted' [[zone2_11.1], badClause aP aQ aB zone2_11.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .ofNat 0xffffffffffffffffffff0000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000001]],
  [[.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x1000000000100000000010000000000, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0xfffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x10000000000ffffffffff0000000000, .negSucc 0x10000000000fffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000000]]],
  [
  0x4000000000001000100000000000100040001000300040001000200040000000000010004000100030002000100010004000000000001000400010003000400010002000400000000000100040001000300020001000100040000000000010004000100030002000100010004000000000001000100000001000100000001,
  0x30001000100010006000200040002000400000003000100060002000400010003000000030001000600020004000100030000000300010007000100060004000400020004000000000001000400010003000200010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_11_0 : Refuted' (freeClauses aP aQ aB [[zone2_11.1]] zone2_11.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .ofNat 0xffffffffffffffffffff0000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000001]],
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
  0x7000200050000000700010001000100000001000400010009000100080003000600020005000000010001000200010004000100080001000300000001000100040001000000010004000100080001000700030005000100050000000100010002000100040001000700010005000100040000000100010003000100000001,
  0x100010004000100020000000100010000000100010001000200000000000100050001000a000100030000000000010004000100020000000000010001000100090001000300000000000100030001000a000100090003],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_11_1 : Refuted' (freeClauses aP aQ aB [[zone2_11.1]] zone2_11.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .ofNat 0xffffffffffffffffffff0000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000001]],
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
  0x5000000010001000300010004000100020000000100010000000100040001000800010007000200050001000500000001000100000001000200010002000000000001000400010009000100080004000600020005000000000001000100010002000000000001000300010002000000060001000100010002000100000001,
  0x1000100040001000800010007000400050002],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_11_2 : Refuted' (freeClauses aP aQ aB [[zone2_11.1]] zone2_11.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .ofNat 0xffffffffffffffffffff0000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000001]],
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
  0x5000000010001000800010000000100040001000900010008000300060002000500000001000100020001000400010008000100030000000100010003000100000001000400010008000200070006000500030005000000010001000200010004000100080001000700040005000200050000000100010002000100000001,
  0x1000100060001000300000000000100050001000200000000000100040001000200000000000100010001000a000100080001000400000000000100030001000b0001000a00030008000100050000000700010001000100000001000400010009000100030000000100010002000100040001000a00010009000300070002,
  0x1000100040001000200000001000100000001000100010002000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_11_3 : Refuted' (freeClauses aP aQ aB [[zone2_11.1]] zone2_11.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .ofNat 0xffffffffffffffffffff0000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000001]],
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
  0x100010004000100080001000700040005000200050000000100010003000100040001000200000001000100000001000400010002000000010001000200010004000100020000000100010002000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_11 : ZoneOK zone2_11 :=
  ⟨by decide +kernel, bad2_11, four free2_11_0 free2_11_1 free2_11_2 free2_11_3⟩

def zone2_12 : Zone := ([[-2, 0, -1, 1], [-1, 2, 2], [1, -2, -1], [2, 1, 1, -1]],
  [(0, [-2, -1, 0, 1], []), (2, [0, -1, -1, 1], [1])])
theorem bad2_12 : Refuted' [[zone2_12.1], badClause aP aQ aB zone2_12.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffffffffffffe, .ofNat 0x20000000001ffffffffff, .negSucc 0x10000000001fffffffffe, .negSucc 0xfffffffffefffffffffefffffffffd]],
  [[.negSucc 0xfffffffffffffffffffefffffffffe], [.negSucc 0x0], [.negSucc 0x10000000002], [.negSucc 0x100000000010000000000], [.negSucc 0xfffffffffeffffffffff0000000000], [.negSucc 0x1], [.negSucc 0x100000000010000000000], [.negSucc 0x10000000000ffffffffff], [.ofNat 0x10000000002, .ofNat 0x20000000000fffffffffe, .ofNat 0x1000000000000000000000000000001, .negSucc 0x1000000000000000000000000000000], [.ofNat 0x2, .ofNat 0x10000000000fffffffffe, .ofNat 0x1000000000000000000000000000001, .negSucc 0x0], [.ofNat 0x2, .ofNat 0x10000000000fffffffffe, .ofNat 0x1000000000000000000000000000001, .negSucc 0x0], [.negSucc 0xfffffffffd, .ofNat 0xfffffffffe, .ofNat 0x1000000000000000000000000000001, .ofNat 0xffffffffffffffffffffffffffffff]]],
  [
  0x5000100040001000400000000000200020001000200000000000200020001000200000000000100010000000000020003000200020001000100020004000000000002000200010002000000000001000400010001000100030000000000010001000000000002000300040002000300010002000400000001000100000001,
  0x10002000600020005000100030000000300010001000000030001000100000003000100060001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_12_0 : Refuted' (freeClauses aP aQ aB [[zone2_12.1]] zone2_12.2 (newAt 0)) :=
  ⟨[[-1, 1]], [
  [[.ofNat 0xfffffffffefffffffffffffffffffe, .ofNat 0x20000000001ffffffffff, .negSucc 0x10000000001fffffffffe, .negSucc 0xfffffffffefffffffffefffffffffd]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000000000000001], [.negSucc 0xffffffffff000000000100000000020000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000001], [.negSucc 0xffffffffff000000000000000000020000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000000000000001], [.negSucc 0xffffffffff000000000100000000010000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000001], [.negSucc 0xffffffffff000000000000000000010000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000001ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffffffffffffff]],
  [[.negSucc 0xffffffffff], [.ofNat 0xffffffffff]]],
  [
  0x400010008000100070001000600010005000000010001000300020004000200080002000700010006000200050000000100010000000200010002000500020003000100020002000500000000000200090002000800010003000000000002000300010005000100030000000a000100010001000900010002000100000001,
  0x1000600010002000000000001000500020006000100090001000700010005000000000001000100010005000100060001000a0001000700010006000000000001000500010004000100060001000900010005000000070001000400010001000100000001000400010008000200050001000400000001000100010001,
  0x1000100040001000200000001000100000001000200010002000000000001000400020005000100080001000600010005000000000001000100010009000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_12_1 : Refuted' (freeClauses aP aQ aB [[zone2_12.1]] zone2_12.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffffffffffffe, .ofNat 0x20000000001ffffffffff, .negSucc 0x10000000001fffffffffe, .negSucc 0xfffffffffefffffffffefffffffffd]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffffffffffffff00000000000000000001], [.negSucc 0x10000000000000000000000000000010000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000000000000001], [.negSucc 0x10000000000000000000000000000010000000002], [.ofNat 0x10000000000000000000000000000000000000000ffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0x10000000000000000000000000000000000000001], [.negSucc 0x10000000000000000000000000000000000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xffffffffff000000000000000000000000000001], [.negSucc 0x10000000000000000000000000000000000000002], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff00000000010000000000ffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000fffffffffe], [.negSucc 0xffffffffffffffffffff00000000000000000000ffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0x10000000000000000000000000000010000000000ffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000fffffffffe], [.negSucc 0x10000000000000000000000000000000000000000ffffffffff]]],
  [
  0x2000000000002000400020008000200070001000400000000000100010001000200000000000200030002000800020007000100060002000500000005000100010001000000010004000100080001000500010004000000010001000200020004000200070004000600030005000200050000000100010003000100000001,
  0x1000100040001000800010005000100040000000100010000000100050001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_12_2 : Refuted' (freeClauses aP aQ aB [[zone2_12.1]] zone2_12.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffffffffffffe, .ofNat 0x20000000001ffffffffff, .negSucc 0x10000000001fffffffffe, .negSucc 0xfffffffffefffffffffefffffffffd]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000000000000001], [.negSucc 0xffffffffff000000000100000000020000000002], [.ofNat 0x100000000000000000000ffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000000000000001], [.negSucc 0xffffffffff000000000100000000010000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000000000000001], [.negSucc 0xffffffffff000000000100000000010000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000100000000000000000001], [.negSucc 0xffffffffff000000000100000000000000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffff00000000010000000000ffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffffffffffffff]]],
  [
  0x8000100030000000100010001000100040001000800010007000100060001000500000001000100030001000400010009000100080001000600010005000000010001000000020001000200050002000300010002000200050000000200020004000200080002000700010004000000010001000800010003000100000001,
  0x50000000000010004000100010001000500010009000100080001000600000000000100060001000200000000000100050001000a000100090001000700010005000000000001000100010005000100060001000a000100070001000600000000000100040001000200000006000100050001000100010000000100040001,
  0x100010004000100070001000600010005000100050000000100010000000100040002000500030008000100060001000500000000000100040002000500010008000100060001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_12_3 : Refuted' (freeClauses aP aQ aB [[zone2_12.1]] zone2_12.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffffffffffffe, .ofNat 0x20000000001ffffffffff, .negSucc 0x10000000001fffffffffe, .negSucc 0xfffffffffefffffffffefffffffffd]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000000000000001], [.negSucc 0xffffffffff000000000000000000010000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000000000000001], [.negSucc 0x10000000000000000000000000000010000000002], [.ofNat 0x1000000000000000000000000000000ffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000000000000001], [.negSucc 0xffffffffff000000000000000000000000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xffffffffff000000000000000000000000000001], [.negSucc 0x10000000000000000000000000000000000000002], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff00000000010000000000ffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffffffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffffffffffffe], [.negSucc 0x10000000000000000000000000000010000000000ffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffffffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffffffffffffff]]],
  [
  0x1000100000001000200010001000100050001000900010005000000000001000400010009000200080001000600020005000000000001000100010009000100060001000400000000000100050001000200000009000100010001000200020004000200070004000600030005000200050000000100010002000100000001,
  0x10002000400020006000100030000000100010000000100050001000800010007000100040000000000010004000100090002000800010006000200050000000000010001000100090001000600010004000000000001000300010008000200070001000600010005000000090001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_12 : ZoneOK zone2_12 :=
  ⟨by decide +kernel, bad2_12, four free2_12_0 free2_12_1 free2_12_2 free2_12_3⟩

def zone2_13 : Zone := ([[-1, -2, -1, 1], [-1, 1], [0, -1, 1], [1, 2, 1, -1]],
  [(0, [0, -1, 0, 1], [0, 1, 1]), (2, [0, 1], [])])
theorem bad2_13 : Refuted' [[zone2_13.1], badClause aP aQ aB zone2_13.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.negSucc 0xffffffffffffffffffff0000000000], [.negSucc 0x100000000010000000000], [.negSucc 0x10000000000], [.negSucc 0x0], [.negSucc 0x10000000000], [.negSucc 0x0], [.negSucc 0xffffffffffffffffffff0000000000], [.negSucc 0x100000000010000000000], [.negSucc 0xfffffffffefffffffffcffffffffff, .ofNat 0x10000000000ffffffffff0000000000, .ofNat 0xfffffffffeffffffffff0000000000, .negSucc 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffefffffffffdffffffffff, .ofNat 0xffffffffffffffffffff0000000000, .ofNat 0xfffffffffeffffffffff0000000000, .ofNat 0x100000000010000000000], [.negSucc 0xfffffffffefffffffffdffffffffff, .ofNat 0xffffffffffffffffffff0000000000, .ofNat 0xfffffffffeffffffffff0000000000, .ofNat 0x100000000010000000000], [.negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0xfffffffffeffffffffff0000000000, .ofNat 0xfffffffffeffffffffff0000000000, .ofNat 0x1000000000100000000010000000000]]],
  [
  0x4000100030000000000010003000100020002000300000000000100030001000200020001000100040000000000010001000000000001000200010002000000000001000100000000000100020001000200000000000100030001000200020003000000000001000300010002000200010001000400000001000100000001,
  0x10005000100040001000300000000000100040001000200000000000100040001000200000003000100050001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_13_0 : Refuted' (freeClauses aP aQ aB [[zone2_13.1]] zone2_13.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]]],
  [
  0x4000100060001000500010004000000010001000000010004000100020000000100010001000100040001000700010006000100040000000100010003000100040001000200000001000100000001000100010005000100030001000400000002000100040001000800010003000000010001000300010007000100000001,
  0x1000100040001000200000001000100030001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_13_1 : Refuted' (freeClauses aP aQ aB [[zone2_13.1]] zone2_13.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0x10000000000fffffffffefffffffffdffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0x10000000000fffffffffefffffffffeffffffffff], [.negSucc 0x10000000000fffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000fffffffffeffffffffff0000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]]],
  [
  0x100010001000800010007000100040000000000010005000100090001000800010004000000000001000200010002000000000001000400010008000100070001000400000005000100000001000500010008000100070002000600010005000000000001000300010002000000090001000100010002000100000001,
  0x1000100040001000200000001000100000001000500010007000100030000000000010004000100080001000700010004000000000001000100010002000000000001000300010007000100060001000400000005000100010001000000010004000100060001000300000001000100000001000200010007000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_13_2 : Refuted' (freeClauses aP aQ aB [[zone2_13.1]] zone2_13.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000fffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000001000000000000000000000000000000]]],
  [
  0x3000100070001000100010000000100040001000700010006000100040000000100010001000100040001000700010006000100040000000100010003000100040001000200000001000100000001000100010005000100040001000300020005000000020001000400010002000000010001000300010006000100000001,
  0x1000100040001000200000001000100000001000200010002000000000001000400010007000100060001000400000000000100010001000800010003000000000001000600010008000100070001000400000000000100050001000200000000000100010001000a00010008000100040000000000010004000100020000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_13_3 : Refuted' (freeClauses aP aQ aB [[zone2_13.1]] zone2_13.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffefffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000ffffffffffffffffffff0000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000fffffffffeffffffffff0000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]]],
  [
  0x1000100030001000200010004000000030001000400010007000100030000000100010000000100040001000200000001000100020001000400010007000100060001000400000001000100050001000000010004000100060001000500010004000000010001000200010004000100020000000100010009000100000001,
  0x10001000400010007000100060001000400000001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_13 : ZoneOK zone2_13 :=
  ⟨by decide +kernel, bad2_13, four free2_13_0 free2_13_1 free2_13_2 free2_13_3⟩

def zone2_14 : Zone := ([[-2, 1, 0, -1], [0, -1, 1], [1, -1, -1, 3], [1, 2, -1, -1]],
  [(0, [], [0, 0, 0, 1]), (2, [0, 0, 0, 1], [0, 1, 1, -1])])
theorem bad2_14 : Refuted' [[zone2_14.1], badClause aP aQ aB zone2_14.2] :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000001, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
  [[.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x1000000000100000000010000000000, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0xfffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x10000000000ffffffffff0000000000, .negSucc 0x10000000000fffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000000]]],
  [
  0x4000000000001000100000000000100030001000200020001000400040000000000010003000100020001000100020004000000000001000300010002000200010004000400000000000100030001000200010001000200040000000000010003000100020001000100020004000000000001000100000001000100000001,
  0x30001000100010005000200040002000400000003000100050001000400020003000000030001000500010004000200030000000300010006000100050002000400040004000000000001000300010002000100010002],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_14_0 : Refuted' (freeClauses aP aQ aB [[zone2_14.1]] zone2_14.2 (newAt 0)) :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000001, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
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
theorem free2_14_1 : Refuted' (freeClauses aP aQ aB [[zone2_14.1]] zone2_14.2 (newAt 1)) :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000001, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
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
theorem free2_14_2 : Refuted' (freeClauses aP aQ aB [[zone2_14.1]] zone2_14.2 (newAt 2)) :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000001, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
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
  0x100010000000100070001000b0001000300000000000100010001000200000000000100060001000c0001000300000000000100040001000b0001000a0002000900030005000000080001000000010004000100020000000000010005000100080001000300000000000100030001000a0001000900010008000300050000,
  0x20000000100010000000100010001000200000000000100020001000200000000000100050001000a00010003000000000001000400010002000000000001000100010009000100080001000400000000000100030001000a0001000900010008000300050000000700010001000100000001000400010008000100030000,
  0x1000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_14_3 : Refuted' (freeClauses aP aQ aB [[zone2_14.1]] zone2_14.2 (newAt 3)) :=
  ⟨[], [
  [[.negSucc 0xffffffffffffffffffff0000000001, .ofNat 0xffffffffff0000000000, .ofNat 0x2fffffffffeffffffffff0000000001, .negSucc 0x10000000000fffffffffdfffffffffe]],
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
theorem ok2_14 : ZoneOK zone2_14 :=
  ⟨by decide +kernel, bad2_14, four free2_14_0 free2_14_1 free2_14_2 free2_14_3⟩

def zone2_15 : Zone := ([[-1, 0, 2, -1], [-1, 1, -2, 1], [0, -1, 1], [0, 1, -1]],
  [(0, [0, 0, -1, 1], [-1, 0, 1]), (2, [0, 0, 1], [0, 0, 1])])
theorem bad2_15 : Refuted' [[zone2_15.1], badClause aP aQ aB zone2_15.2] :=
  ⟨[], [
  [[.negSucc 0xfffffffffe00000000000000000000, .ofNat 0xfffffffffe0000000000ffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff]],
  [[.negSucc 0xffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffff], [.negSucc 0x100000000000000000000], [.negSucc 0x10000000001], [.negSucc 0x100000000000000000000], [.negSucc 0x100000000000000000000], [.negSucc 0xffffffffff00000000000000000000], [.negSucc 0x10000000000], [.negSucc 0xfffffffffcfffffffffeffffffffff, .ofNat 0xffffffffff00000000010000000000, .ofNat 0x1000000000000000000000000000001, .negSucc 0x1000000000000000000000000000000], [.negSucc 0xfffffffffcffffffffffffffffffff, .ofNat 0xfffffffffe00000000010000000000, .ofNat 0x1000000000000000000000000000001, .negSucc 0x0], [.negSucc 0xfffffffffcffffffffffffffffffff, .ofNat 0xfffffffffe00000000010000000000, .ofNat 0x1000000000000000000000000000001, .negSucc 0x0], [.negSucc 0xfffffffffd0000000000ffffffffff, .ofNat 0xfffffffffd00000000010000000000, .ofNat 0x1000000000000000000000000000001, .ofNat 0xffffffffffffffffffffffffffffff]]],
  [
  0x2000100030000000000010003000100020001000100010004000000000001000300010002000100010001000400000000000100020001000100010003000000000001000300010002000100010001000400000000000100030001000200010001000100040000000000010003000100020001000300000001000100000001,
  0x10001000600010004000100030000000300010001000000030001000100000003000100060002000500020004000100040000000000010002000100010001000300000000000100030001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_15_0 : Refuted' (freeClauses aP aQ aB [[zone2_15.1]] zone2_15.2 (newAt 0)) :=
  ⟨[], [
  [[.negSucc 0xfffffffffe00000000000000000000, .ofNat 0xfffffffffe0000000000ffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000ffffffffff], [.negSucc 0xfffffffffffffffffffe00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x100010001000200000003000100040001000800020007000100040000000100010000000100040001000600010003000000010001000200010004000100090001000300000001000100040001000000010004000100080001000500010004000000010001000200010004000100020000000100010003000100000001,
  0x100010004000100070001000600010004000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_15_1 : Refuted' (freeClauses aP aQ aB [[zone2_15.1]] zone2_15.2 (newAt 1)) :=
  ⟨[], [
  [[.negSucc 0xfffffffffe00000000000000000000, .ofNat 0xfffffffffe0000000000ffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000010000000000], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000001]],
  [[.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0x100000000000000000000000000000000000000010000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000010000000000], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000001]],
  [[.ofNat 0x10000000000fffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000fffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000000]]],
  [
  0x9000100040001000100010000000100040001000700010006000100050001000500000001000100010001000400010009000100030000000100010003000100040001000800010003000000010001000000010001000100030001000300000002000100040001000800010003000000010001000900010002000100000001,
  0x400000000000100050001000900010003000000000001000100010002000100070001000b00020005000000000001000100010002000100060001000900010005000000000001000200010009000100030000000000010001000200020001000b000100090001000500000006000100000001000400010009000100030000,
  0x1000100040001000600010005000100040000000100010000000100050001000800010007000200060002000500000000000100040001000800010007000100060001000500000000000100010001000800010003000000000001000600010008000100070001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_15_2 : Refuted' (freeClauses aP aQ aB [[zone2_15.1]] zone2_15.2 (newAt 2)) :=
  ⟨[], [
  [[.negSucc 0xfffffffffe00000000000000000000, .ofNat 0xfffffffffe0000000000ffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000010000000000], [.ofNat 0x100000000000000000000ffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff000000000200000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffff0000000001fffffffffeffffffffff], [.negSucc 0xffffffffff0000000001ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0x100000000000000000000ffffffffff00000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]]],
  [
  0x100010001000200000003000100040001000800020007000100040000000100010000000100040001000200000001000100020001000400010009000100060001000400000001000100070001000000010004000100050001000300000001000100020001000400010008000100030000000100010003000100000001,
  0x100010004000100070001000600010004000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_15_3 : Refuted' (freeClauses aP aQ aB [[zone2_15.1]] zone2_15.2 (newAt 3)) :=
  ⟨[], [
  [[.negSucc 0xfffffffffe00000000000000000000, .ofNat 0xfffffffffe0000000000ffffffffff, .ofNat 0xffffffffff0000000000, .negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff00000000000000000000], [.negSucc 0x100000000000000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0x100000000000000000000000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffff0000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff00000000000000000000], [.negSucc 0x100000000000000000000000000000000000000010000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xfffffffffffffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]]],
  [
  0x100040001000900010008000100070001000500000000000100060001000800010003000000000001000300010009000100080001000700010005000000060001000100010000000100010001000300010002000100040000000200010004000100080001000700010004000000010001000200010005000100000001,
  0x2000000010001000000010004000100080001000700010004000000010001000200010004000100080001000700010006000100050000000100010007000100000001000400010007000100030000000100010001000100040001000700010006000100040000000100010000000100050001000a00010007000100040000,
  0x100010004000100020000000100010000000100010001000200000003000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_15 : ZoneOK zone2_15 :=
  ⟨by decide +kernel, bad2_15, four free2_15_0 free2_15_1 free2_15_2 free2_15_3⟩

def zone2_16 : Zone := ([[-1, -2, 1], [-1, 1], [0, 0, -1, 1], [0, 0, 1, -1], [1, 3, 0, -1]],
  [(0, [-1, -2, 0, 1], [0, 0, 1]), (2, [0, -1, 0, 1], [0, 1])])
theorem bad2_16 : Refuted' [[zone2_16.1], badClause aP aQ aB zone2_16.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffcfffffffffe]],
  [[.negSucc 0xfffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000], [.negSucc 0x20000000001], [.negSucc 0x10000000000], [.negSucc 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000], [.negSucc 0x10000000000], [.negSucc 0x100000000000000000000], [.ofNat 0x100000000020000000001, .ofNat 0xffffffffffffffffffff, .ofNat 0xffffffffff00000000010000000000, .negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0x100000000010000000001, .negSucc 0x0, .ofNat 0xffffffffff00000000010000000000, .ofNat 0xffffffffff0000000000], [.ofNat 0x100000000010000000001, .negSucc 0x0, .ofNat 0xffffffffff00000000010000000000, .ofNat 0xffffffffff0000000000], [.ofNat 0x100000000000000000001, .negSucc 0x100000000000000000000, .ofNat 0xffffffffff00000000010000000000, .ofNat 0x10000000000ffffffffff0000000000]]],
  [
  0x3000000000001000200020001000100030000000000010002000100020000000000010002000100020000000000010003000100020001000100010004000000000001000200010002000000000001000200020002000000000001000200020001000100030000000000010003000100010001000300000001000100000001,
  0x1000100050002000400010003000000010001000100000001000100010000000300010006000100050001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_16_0 : Refuted' (freeClauses aP aQ aB [[zone2_16.1]] zone2_16.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffcfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0xffffffffff000000000100000000030000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000020000000000], [.negSucc 0xffffffffff000000000000000000030000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000100000000020000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000020000000000], [.negSucc 0xffffffffff000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000001ffffffffff], [.negSucc 0xfffffffffeffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x6000100080001000700010004000000000001000500010009000100030000000000010001000100080001000300000000000100040001000800010007000100040000000700010004000100010001000000010004000100090001000300000001000100020001000400010005000100030000000100010003000100000001,
  0x1000100040001000700010003000000010001000000010005000100020000000000010004000100080001000700010006000100050000000000010001000100090001000700020004000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_16_1 : Refuted' (freeClauses aP aQ aB [[zone2_16.1]] zone2_16.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffcfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffffffffffffff00000000010000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0xffffffffffffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000000000000000000000010000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]]],
  [
  0x3000000010001000300010004000100080001000300000001000100000001000400010006000200030000000100010001000100040001000200000001000100030001000400010002000000010001000000010001000100020000000200010004000100080001000600010004000000010001000900010002000100000001,
  0x100010004000100060001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_16_2 : Refuted' (freeClauses aP aQ aB [[zone2_16.1]] zone2_16.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffcfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0xffffffffff000000000100000000030000000001], [.ofNat 0x100000000000000000000fffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000100000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000100000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffff000000000100000000010000000000], [.negSucc 0xffffffffff000000000100000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x60000000800010000000100050001000a0001000300000000000100010001000900020008000100040000000000010004000100020000000700010009000100010001000300010000000100040001000800010006000300040000000100010002000100040001000600010005000100040000000100010002000100000001,
  0x6000100080001000700010004000000000001000400010009000100030000000000010005000100020000000000010001000100080002000c0001000900010005000000000001000100010002000000000001000100010002000100080001000c00010005000000000001000100010005000100080001000c000100090001,
  0x7000100030000000100010000000100010001000200000000000100050001000800010007000100040000000000010004000100090001000300000000000100010001000a00010008000100040000000000010003000100020000000700010001000100000001000400010009000100070002000400000001000100000001,
  0x1000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_16_3 : Refuted' (freeClauses aP aQ aB [[zone2_16.1]] zone2_16.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffdffffffffff, .ofNat 0xffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffcfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0xffffffffff000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff00000000010000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0xffffffffff000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffff000000000000000000010000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xfffffffffeffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000ffffffffff0000000000]]],
  [
  0x6000100030000000100010003000100040001000800010003000000010001000000010002000100020000000000010004000100020000000000010001000100070001000300000000000100050001000700010003000000050001000100010002000100040001000700010005000100040000000100010002000100000001,
  0x1000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_16 : ZoneOK zone2_16 :=
  ⟨by decide +kernel, bad2_16, four free2_16_0 free2_16_1 free2_16_2 free2_16_3⟩

def zone2_17 : Zone := ([[-1, -1, 1], [-1, 2, -1, 1], [0, 0, -1, 1], [0, 0, 1, -1], [1, 2, -1]],
  [(0, [-1, -1, 1], [0, 0, 1]), (2, [0, 0, 1], [0, 1])])
theorem bad2_17 : Refuted' [[zone2_17.1], badClause aP aQ aB zone2_17.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xffffffffff0000000001ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffeffffffffff], [.negSucc 0x100000000000000000000], [.negSucc 0xffffffffff00000000010000000001], [.negSucc 0x10000000000], [.negSucc 0x100000000000000000000], [.negSucc 0x10000000000], [.negSucc 0xffffffffff00000000000000000000], [.negSucc 0x100000000000000000000], [.ofNat 0x100000000020000000001, .ofNat 0xffffffffffffffffffff, .ofNat 0xffffffffff00000000010000000000, .negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0x100000000010000000001, .negSucc 0x0, .ofNat 0xffffffffff00000000010000000000, .ofNat 0xffffffffff0000000000], [.ofNat 0x100000000010000000001, .negSucc 0x0, .ofNat 0xffffffffff00000000010000000000, .ofNat 0xffffffffff0000000000], [.ofNat 0x100000000000000000001, .negSucc 0x100000000000000000000, .ofNat 0xffffffffff00000000010000000000, .ofNat 0x10000000000ffffffffff0000000000]]],
  [
  0x1000200040000000000010003000100020000000000020004000100020001000300000000000200040001000200010001000200040000000000020004000100020001000300000000000200030001000200010003000000000002000400010002000100010002000400000000000100010001000200000001000100000001,
  0x10002000700010005000100040002000400000001000100010000000100010001000000030002000600010005000100030000000000020004000100020001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_17_0 : Refuted' (freeClauses aP aQ aB [[zone2_17.1]] zone2_17.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xffffffffff0000000001ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffe00000000010000000000], [.negSucc 0xffffffffffffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff00000000010000000000], [.negSucc 0xffffffffffffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000ffffffffff], [.negSucc 0xfffffffffffffffffffe00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x1000500010009000100030000000000010001000100050001000600010004000000000001000500010004000100060001000a0001000700010006000000070001000400010001000100000001000400010009000100030000000100010002000100040001000800010005000100040000000100010003000100000001,
  0x10001000400010007000100030000000100010000000100050001000200000000000100040001000800010006000100040000000000010004000100010001000500010004000000000001000600010007000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_17_1 : Refuted' (freeClauses aP aQ aB [[zone2_17.1]] zone2_17.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xffffffffff0000000001ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffe00000000000000000000], [.negSucc 0x10000000000ffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0x10000000000ffffffffff00000000010000000001], [.ofNat 0xffffffffffffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000ffffffffff00000000000000000000], [.negSucc 0x10000000000ffffffffff00000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000ffffffffff00000000000000000001], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000fffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0x10000000000fffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]]],
  [
  0x8000100030000000100010000000200040002000700010006000100040000000100010000000100020001000900010003000000000002000400020009000100070001000400000000000200050002000900010007000100060002000500000000000100030001000900010003000000060001000100010002000100000001,
  0x1000200040002000800010006000100040000000100010003000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_17_2 : Refuted' (freeClauses aP aQ aB [[zone2_17.1]] zone2_17.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xffffffffff0000000001ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0x10000000000000000000000000000020000000001], [.ofNat 0x100000000000000000000fffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000ffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffffffffffffff0000000000]]],
  [
  0x7000100060000000800010000000100040001000800010003000000000001000100010002000000000002000300020009000300070001000400000007000100010001000000010004000100080001000600010004000000010001000200020004000200080003000600010005000200050000000100010002000100000001,
  0x10006000100070001000300000000000100010001000200000000000100070001000200000000000100020001000800010003000000000001000200010003000100070001000b00010005000000000001000100010002000100070001000b0001000500000003000100000001000100010004000100060001000a0002,
  0x1000100040001000700010003000000010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_17_3 : Refuted' (freeClauses aP aQ aB [[zone2_17.1]] zone2_17.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffeffffffffff, .ofNat 0xffffffffff0000000001ffffffffff, .ofNat 0xffffffffff00000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0xffffffffffffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0x10000000000ffffffffff00000000010000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffff00000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000ffffffffff00000000000000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff00000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xfffffffffffffffffffe00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000fffffffffe00000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000ffffffffff0000000000]]],
  [
  0x600010004000000010001000300010004000100080001000300000001000100000001000200010002000000000001000400010002000000000001000100010008000100030000000000010001000100050002000a000100040000000500010001000100020001000400010005000100030000000100010002000100000001,
  0x100020004000200080001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_17 : ZoneOK zone2_17 :=
  ⟨by decide +kernel, bad2_17, four free2_17_0 free2_17_1 free2_17_2 free2_17_3⟩

def zone2_18 : Zone := ([[-2, -1, 1], [-2, 1, 0, -1], [1, -1, -1, 3]],
  [(0, [], [0, 0, 0, 1]), (2, [0, 0, 0, 1], [0, 1, 1, -1])])
theorem bad2_18 : Refuted' [[zone2_18.1], badClause aP aQ aB zone2_18.2] :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000001, .ofNat 0x2fffffffffeffffffffff0000000001]],
  [[.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x0], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x1000000000100000000010000000000, .negSucc 0xfffffffffefffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0xfffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x1000000000100000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x1fffffffffeffffffffff0000000000], [.ofNat 0x10000000000ffffffffff0000000000, .negSucc 0x10000000000fffffffffeffffffffff, .negSucc 0xfffffffffefffffffffeffffffffff, .ofNat 0x2fffffffffeffffffffff0000000000]]],
  [
  0x4000000000001000100000000000100030001000200040001000200040000000000010003000100020002000100010004000000000001000300010002000400010002000400000000000100030001000200020001000100040000000000010003000100020002000100010004000000000001000100000001000100000001,
  0x30001000100010005000200040002000400000003000100050002000400010003000000030001000500020004000100030000000300010006000100050004000400020004000000000001000300010002000200010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_18_0 : Refuted' (freeClauses aP aQ aB [[zone2_18.1]] zone2_18.2 (newAt 0)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000001, .ofNat 0x2fffffffffeffffffffff0000000001]],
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
theorem free2_18_1 : Refuted' (freeClauses aP aQ aB [[zone2_18.1]] zone2_18.2 (newAt 1)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000001, .ofNat 0x2fffffffffeffffffffff0000000001]],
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
theorem free2_18_2 : Refuted' (freeClauses aP aQ aB [[zone2_18.1]] zone2_18.2 (newAt 2)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000001, .ofNat 0x2fffffffffeffffffffff0000000001]],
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
theorem free2_18_3 : Refuted' (freeClauses aP aQ aB [[zone2_18.1]] zone2_18.2 (newAt 3)) :=
  ⟨[], [
  [[.ofNat 0xfffffffffefffffffffe, .negSucc 0xffffffffffffffffffff0000000001, .ofNat 0x2fffffffffeffffffffff0000000001]],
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
theorem ok2_18 : ZoneOK zone2_18 :=
  ⟨by decide +kernel, bad2_18, four free2_18_0 free2_18_1 free2_18_2 free2_18_3⟩

def zone2_19 : Zone := ([[-1, 1, 2, -1], [0, -1, 1], [0, 0, -2, 1], [0, 2, 0, -1]],
  [(0, [0, -1, -1, 1], [-1, 0, 0, 1]), (1, [1, 0, -1, 1], [0, -1, 0, 1])])
theorem bad2_19 : Refuted' [[zone2_19.1], badClause aP aQ aB zone2_19.2] :=
  ⟨[], [
  [[.negSucc 0xfffffffffdffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0xfffffffffe00000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff]],
  [[.negSucc 0xfffffffffeffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff], [.negSucc 0x100000000010000000000], [.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0xffffffffff00000000000000000001], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffdffffffffff0000000000], [.negSucc 0x10000000000], [.ofNat 0x1000000000000000000010000000001, .negSucc 0xffffffffff00000000000000000000, .ofNat 0x100000000000000000001, .ofNat 0xffffffffff], [.ofNat 0x1000000000000000000010000000001, .ofNat 0xffffffffffffffffffff, .ofNat 0x1, .negSucc 0x0], [.ofNat 0x1000000000000000000000000000001, .negSucc 0x1000000000000000000000000000000, .ofNat 0x100000000000000000001, .ofNat 0x100000000000000000000ffffffffff], [.ofNat 0x1000000000000000000000000000001, .negSucc 0x0, .ofNat 0x1, .ofNat 0xffffffffffffffffffffffffffffff]]],
  [
  0x1000100020000000000010003000200020002000100010004000000000001000300020002000100010001000400000000000100040001000200010003000000000001000300020002000100010002000400000000000100030003000200020001000200040000000000010003000100020001000300000001000100000001,
  0x10001000100000001000100060003000500020004000200040000000300010001000000030001000100010006000100050001000400000000000100030001000100010003000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_19_0 : Refuted' (freeClauses aP aQ aB [[zone2_19.1]] zone2_19.2 (newAt 0)) :=
  ⟨[], [
  [[.negSucc 0xfffffffffdffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0xfffffffffe00000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000020000000000], [.ofNat 0xffffffffffffffffffff000000000000000000000000000000], [.negSucc 0xffffffffffffffffffff000000000000000000000000000001]],
  [[.ofNat 0xffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffff000000000100000000020000000000], [.ofNat 0xffffffffffffffffffff000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000010000000000], [.ofNat 0xfffffffffffffffffffe000000000000000000000000000000], [.negSucc 0xffffffffffffffffffff000000000000000000000000000001]],
  [[.ofNat 0xffffffffff00000000010000000000ffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xfffffffffffffffffffe000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0xfffffffffe00000000020000000000ffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]],
  [[.ofNat 0xfffffffffe00000000010000000000fffffffffe], [.negSucc 0xfffffffffe00000000010000000000ffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0xffffffffff00000000020000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000000000000000]],
  [[.ofNat 0xfffffffffe00000000010000000000fffffffffe], [.negSucc 0xffffffffff00000000010000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]]],
  [
  0x200040002000800010007000100050002000500000001000100010001000400010002000000010001000300010004000100080001000700010004000000010001000000010001000100040001000300010002000100050000000200010004000100080001000700010004000000010001000900010003000100000001,
  0x100010004000100020000000100010000000100050001000200000000000100040001000800010007000100040000000000010001000100060001000300000000000100030001000800020007000100060001000500000008000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_19_1 : Refuted' (freeClauses aP aQ aB [[zone2_19.1]] zone2_19.2 (newAt 1)) :=
  ⟨[], [
  [[.negSucc 0xfffffffffdffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0xfffffffffe00000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffff000000000000000000000000000000], [.negSucc 0xffffffffffffffffffff000000000100000000010000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffff000000000000000000010000000000], [.negSucc 0xffffffffffffffffffff000000000000000000010000000001]],
  [[.ofNat 0x100000000000000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffe000000000000000000000000000000], [.negSucc 0xffffffffffffffffffff000000000100000000010000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffe000000000000000000010000000000], [.negSucc 0xffffffffffffffffffff000000000000000000010000000001]],
  [[.ofNat 0xffffffffff0000000000fffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000020000000000]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000020000000000]],
  [[.ofNat 0xffffffffff0000000000fffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffff], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.negSucc 0xffffffffffffffffffff000000000000000000010000000000]]],
  [
  0x400000000000100040001000200000000000100050001000800010007000100060001000500000000000100030001000a000100030000000000010005000100080001000300000000000100010001000200000000000100010001000400020009000300080002000500000007000100080001000100010002000100000001,
  0x100060001000900020007000200040000000000010005000100080001000300000000000100010001000200000000000100040001000900030008000200070001000500000007000100050001000100010000000100040001000700020006000100050002000500000001000100000001000200010009000100070001,
  0x1000100040001000800010006000100040000000100010000000100050001000800010006000100040000000000010004000100080002000700020006000100050000000000010001000100080001000700010006000100050000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_19_2 : Refuted' (freeClauses aP aQ aB [[zone2_19.1]] zone2_19.2 (newAt 2)) :=
  ⟨[], [
  [[.negSucc 0xfffffffffdffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0xfffffffffe00000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000020000000000], [.ofNat 0x100000000000000000000000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000010000000000], [.ofNat 0xffffffffffffffffffff000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000010000000000], [.ofNat 0xffffffffffffffffffff000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xffffffffff0000000001ffffffffffffffffffff], [.negSucc 0xffffffffff000000000200000000000000000000], [.ofNat 0xfffffffffffffffffffe000000000000000000000000000000], [.negSucc 0x100000000000000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0xfffffffffe00000000020000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffe0000000001fffffffffffffffffffe], [.negSucc 0xfffffffffe0000000001ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0xffffffffff00000000020000000000ffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffe0000000001fffffffffffffffffffe], [.negSucc 0xffffffffff0000000001ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x100000000000000000000000000000000000000000000000000]]],
  [
  0x9000100030000000900010005000100010001000000010004000100050001000300000001000100000001000200010002000000000001000400010008000100070001000400000000000100050001000800010007000100060001000500000000000100030001000800010003000000090001000100010003000100000001,
  0x10001000400010002000000010001000000010002000100020000000000010004000100080004000700030006000200050000000000010001000100090001000700020004000000000001000300010002000000000001000500010009000100080001000400000000000100010001000200000000000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem free2_19_3 : Refuted' (freeClauses aP aQ aB [[zone2_19.1]] zone2_19.2 (newAt 3)) :=
  ⟨[], [
  [[.negSucc 0xfffffffffdffffffffff0000000000, .ofNat 0xffffffffff0000000000, .ofNat 0xfffffffffe00000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff]],
  [[.ofNat 0x10000000000000000000000000000000000000000, .ofNat 0x100000000000000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffefffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000010000000000], [.ofNat 0xffffffffffffffffffff000000000000000000000000000000], [.negSucc 0xffffffffffffffffffff000000000100000000010000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000010000000000], [.ofNat 0xffffffffffffffffffff000000000100000000000000000000], [.negSucc 0xffffffffffffffffffff000000000100000000000000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffff000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffe000000000000000000000000000000], [.negSucc 0xffffffffffffffffffff000000000100000000010000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffe000000000100000000000000000000], [.negSucc 0xffffffffffffffffffff000000000100000000000000000001]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0xfffffffffe0000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000020000000000]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000010000000000]],
  [[.ofNat 0xfffffffffe0000000000fffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffff], [.ofNat 0xffffffffffffffffffff0000000000ffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff000000000100000000000000000000]]],
  [
  0x8000100070002000500000000000100050001000200000000000100010001000200000000000100040001000900030008000200070001000500000007000100050001000100010000000100040001000800010006000100040000000100010002000100040001000700010006000100040000000100010002000100000001,
  0x100010004000100080001000600010004000000010001000000010005000100080001000700010006000100050000000000010004000100080002000700010006000100050000000000010001000100080001000700010006000100050000000000010006000100090002],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok2_19 : ZoneOK zone2_19 :=
  ⟨by decide +kernel, bad2_19, four free2_19_0 free2_19_1 free2_19_2 free2_19_3⟩

end Jam
