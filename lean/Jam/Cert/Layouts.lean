import Jam.UpperBase
/-! # The layouts, and certificates that they leave no free place. Written by up.py. -/
set_option maxRecDepth 100000
namespace Jam

def zoneL_eq : List Clause := [[[[-1, 1]]], [[[0, -1, 1]]], [[[0, 1, -1]]]]
def layL_eq : List (Place Form) := [(0, [-1, 1], []), (0, [0, 1], [0, 1])]
theorem freeL_eq0 : Refuted (freeClauses pL vA vB zoneL_eq layL_eq (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xffffffffff0000000000]],
  [[.negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x7000100080001000300000000000100060001000200000000000100010001000200000000000100020001000500010009000100040000000900010006000100020001000300010000000100040001000200000003000100000001000300010005000100070001000400000002000100030001000400010001000100000001,
  0x100010004000100020000000300010000000100030001000200000000000100050001000700010003000000000001000200010002000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_eq1 : Refuted (freeClauses pL vA vB zoneL_eq layL_eq (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xffffffffff0000000000]],
  [[.negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x10000000000ffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x100020001000200000000000100040001000500010003000000000001000100010006000100030000000000010003000100050001000300000008000100030001000200010001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_eq2 : Refuted (freeClauses pL vA vB zoneL_eq layL_eq (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xffffffffff0000000000]],
  [[.negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0x100000000000000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x2000000000001000100010004000100030000000200010009000100030001000000010004000100020000000300010000000100020001000600010003000000000001000400010002000000000001000100010002000000000001000100010004000100030000000200010009000100030001000500010001000100000001,
  0x100010004000100050001000600010004000000030001000000010005000100060001000300000000000100040001000200000000000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_eq3 : Refuted (freeClauses pL vA vB zoneL_eq layL_eq (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xffffffffff0000000000]],
  [[.negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0x1000000000000000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]]],
  [
  0x1000100010006000100030000000000010003000100020000000b00010003000100000001000200010002000000000001000400010002000000000001000100010006000100030000000000010003000100020000000b0001000300010002000100040001000600010003000000030001000400010001000100000001,
  0x1000100040001000600010003000000030001000000010002000100020000000000010004000100020000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneL_succ : List Clause := [[[[-1, 1]]], [[[-1, -1, 1]]], [[[1, 1, -1]]]]
def layL_succ : List (Place Form) := [(0, [], [0, 1]), (0, [0, 0, 1], [0, 1])]
theorem freeL_succ0 : Refuted (freeClauses pL vA vB zoneL_succ layL_succ (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff]],
  [[.negSucc 0xfffffffffefffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x3000100030001000400010002000000030001000000010004000100020000000300010001000100040001000600010003000000030001000300010004000100020000000300010000000100010001000200010003000000020001000200010004000100070001000300000003000100090001000500010001000100000001,
  0x10001000400010005000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_succ1 : Refuted (freeClauses pL vA vB zoneL_succ layL_succ (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff]],
  [[.negSucc 0xfffffffffefffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000ffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x100010004000100020000000300010000000100050001000200000000000100040001000700010003000000000001000100010002000000000001000300010006000100030000000b0001000300010000000100040001000200000003000100020001000400010002000000030001000800010001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_succ2 : Refuted (freeClauses pL vA vB zoneL_succ layL_succ (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff]],
  [[.negSucc 0xfffffffffefffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0x100000000000000000000ffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x3000100030001000400010002000000030001000000010004000100060001000300000003000100010001000400010006000100030000000300010003000100040001000200000003000100000001000100010002000100030000000200010002000100040001000200000003000100090001000500010001000100000001,
  0x10001000400010005000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_succ3 : Refuted (freeClauses pL vA vB zoneL_succ layL_succ (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff]],
  [[.negSucc 0xfffffffffefffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]]],
  [
  0x1000100040001000200000003000100000001000200010002000000000001000400010002000000000001000100010002000000000001000300010006000100030000000b0001000300010000000100040001000200000003000100020001000400010002000000030001000400010001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneL_one3 : List Clause := [[[[-1, 1]]], [[[1, -1]]], [[[-3, 0, 1]]], [[[3, 0, -1]]]]
def layL_one3 : List (Place Form) := [(0, [1], []), (2, [2], [1])]
theorem freeL_one30 : Refuted (freeClauses pL vA vB zoneL_one3 layL_one3 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.negSucc 0xfffffffffe]],
  [[.ofNat 0xfffffffffffffffffffd]],
  [[.negSucc 0xfffffffffffffffffffc]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0x100000000000000000000fffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0xfffffffffffffffffffefffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffff]]],
  [
  0x70001000400010000000100040001000600010003000000040001000100010004000100060001000300000004000100030001000200010004000100050001000400000004000100000001000100010002000000000001000300010005000100080001000400000003000100040001000c0001000500010002000100000001,
  0x1000200010002000000000001000100010005000100070001000400000001000100000001000100010007000100030000000000010006000100020000000000010001000100060001000800010004000000010001000000010001000100020000000000010001000100050001000900010004000000030001000a0001,
  0x10001000400010002000000040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_one31 : Refuted (freeClauses pL vA vB zoneL_one3 layL_one3 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.negSucc 0xfffffffffe]],
  [[.ofNat 0xfffffffffffffffffffd]],
  [[.negSucc 0xfffffffffffffffffffc]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffefffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x10000000000fffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x10000000000fffffffffefffffffffd], [.negSucc 0x10000000000fffffffffffffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0x10000000000fffffffffffffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffefffffffffd], [.negSucc 0x10000000000fffffffffefffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0x10000000000fffffffffefffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]]],
  [
  0x4000100020000000400010000000100020001000200000000000100040001000200000000000100010001000600010003000000000001000100010004000100030000000100010008000100040001000000010004000100050001000300000004000100020001000400010002000000040001000600010002000100000001,
  0x10001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_one32 : Refuted (freeClauses pL vA vB zoneL_one3 layL_one3 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.negSucc 0xfffffffffe]],
  [[.ofNat 0xfffffffffffffffffffd]],
  [[.negSucc 0xfffffffffffffffffffc]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0x100000000000000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0x100000000000000000000fffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0x100000000000000000000fffffffffe], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffffffffffffd], [.negSucc 0x100000000000000000000fffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffe], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffffffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffff]]],
  [
  0x80001000400010000000100040001000600010003000000040001000100010004000100060001000300000004000100000001000400010005000100030000000100010004000100000001000100010002000000000001000300010005000100080001000400000003000100040001000b0001000600010002000100000001,
  0x10005000100060001000300000000000100010001000500010007000100040000000100010000000100010001000700010003000000000001000700010002000000000001000100010006000100030000000000010002000100020000000000010001000100060001000a000100040000000300010009000100010001,
  0x1000100040001000500010003000000040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_one33 : Refuted (freeClauses pL vA vB zoneL_one3 layL_one3 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.negSucc 0xfffffffffe]],
  [[.ofNat 0xfffffffffffffffffffd]],
  [[.negSucc 0xfffffffffffffffffffc]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0x1000000000000000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0x10000000000fffffffffffffffffffe], [.ofNat 0xffffffffffffffffffff0000000000fffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0xfffffffffffffffffffefffffffffe], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffefffffffffd], [.negSucc 0x10000000000fffffffffefffffffffe], [.ofNat 0xffffffffffffffffffff0000000000fffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffff]]],
  [
  0x20001000200000003000100040001000500010003000000040001000000010004000100070001000300000004000100020001000400010002000000040001000a0001000100010000000100040001000500010003000000040001000000010003000100050001000300000001000100040001000800010002000100000001,
  0x100010004000100060001000300000004000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneL_one5 : List Clause := [[[[-1, 1]]], [[[1, -1]]], [[[-5, 0, 1]]], [[[5, 0, -1]]]]
def layL_one5 : List (Place Form) := [(0, [], []), (1, [1], [2]), (3, [1], [4])]
theorem freeL_one50 : Refuted (freeClauses pL vA vB zoneL_one5 layL_one5 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.negSucc 0xfffffffffe]],
  [[.ofNat 0xfffffffffffffffffffb]],
  [[.negSucc 0xfffffffffffffffffffa]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffeffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffd], [.negSucc 0x100000000000000000000fffffffffffffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffd], [.negSucc 0x100000000000000000000fffffffffffffffffffe]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffc]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0x100000000000000000000fffffffffffffffffffc]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0xfffffffffffffffffffffffffffffefffffffffc]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0x100000000000000000000fffffffffefffffffffc]]],
  [
  0x20000000c00010007000100040001000000010004000100060001000300000004000100010001000400010006000100030000000400010000000100040001000500010003000000010001000400010000000100010001000300010003000000020001000400010002000000040001000c0001000500010002000100000001,
  0x10001000400010002000000040001000000010002000100020000000000010001000100050001000700010004000000010001000000010001000100070001000300000000000100060001000700010003000000000001000100010006000100030000000100010000000100010001000200000000000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_one51 : Refuted (freeClauses pL vA vB zoneL_one5 layL_one5 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.negSucc 0xfffffffffe]],
  [[.ofNat 0xfffffffffffffffffffb]],
  [[.negSucc 0xfffffffffffffffffffa]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x10000000000ffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffd], [.negSucc 0x1000000000000000000000000000000fffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffe]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffd], [.negSucc 0x1000000000000000000000000000000fffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffe]],
  [[.ofNat 0x10000000000fffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0x1000000000000000000000000000000fffffffffc]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffc]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffc]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0xfffffffffffffffffffffffffffffefffffffffc]]],
  [
  0x100030001000900010003000000000001000200010006000100030000000e00010000000100020001000200000000000100010001000500010003000000090001000100010008000100040001000000010004000100050001000300000004000100020001000400010002000000040001000600010002000100000001,
  0x1000100040001000200000004000100000001000200010002000000000001000400010002000000000001000100010006000100030000000000010007000100090001000300000000000100010001000a000100030000000000010001000100080001000b00010004000000030001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_one52 : Refuted (freeClauses pL vA vB zoneL_one5 layL_one5 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.negSucc 0xfffffffffe]],
  [[.ofNat 0xfffffffffffffffffffb]],
  [[.negSucc 0xfffffffffffffffffffa]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0x100000000000000000000ffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0x100000000000000000000fffffffffefffffffffd], [.negSucc 0x100000000000000000000fffffffffffffffffffe]],
  [[.ofNat 0xffffffffff0000000000fffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffd], [.negSucc 0x100000000000000000000fffffffffffffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0x100000000000000000000fffffffffffffffffffd], [.negSucc 0x100000000000000000000fffffffffffffffffffe]],
  [[.ofNat 0xffffffffff0000000000fffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffd], [.negSucc 0x100000000000000000000fffffffffffffffffffe]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0x100000000000000000000fffffffffefffffffffb], [.negSucc 0x100000000000000000000fffffffffffffffffffc]],
  [[.ofNat 0x100000000000000000000fffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0x100000000000000000000fffffffffffffffffffc]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0x100000000000000000000fffffffffefffffffffb], [.negSucc 0x100000000000000000000fffffffffefffffffffc]],
  [[.ofNat 0xffffffffff0000000000fffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0x100000000000000000000fffffffffefffffffffc]]],
  [
  0x40001000c000100010001000000010004000100060001000300000004000100010001000400010007000100030000000400010003000100040001000500010003000000040001000000010002000100040001000300000002000100040001000500010003000000040001000c000100010001000600010002000100000001,
  0x1000100040001000500010003000000040001000000010002000100030001000300000003000100040001000500010003000000040001000000010004000100080001000300000004000100020001000400010005000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_one53 : Refuted (freeClauses pL vA vB zoneL_one5 layL_one5 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.negSucc 0xfffffffffe]],
  [[.ofNat 0xfffffffffffffffffffb]],
  [[.negSucc 0xfffffffffffffffffffa]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x1000000000000000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffeffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffd], [.negSucc 0x1000000000000000000000000000000fffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffd], [.negSucc 0x1000000000000000000000000000000fffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffd], [.negSucc 0x1000000000000000000000000000000fffffffffe]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0x1000000000000000000000000000000fffffffffd], [.negSucc 0x1000000000000000000000000000000fffffffffe]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0x1000000000000000000000000000000fffffffffc]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffb], [.negSucc 0x1000000000000000000000000000000fffffffffc]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffb], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffc]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffb], [.negSucc 0xfffffffffffffffffffffffffffffffffffffffc]]],
  [
  0x3000100000001000600010002000000000001000400010007000100030000000d00010000000100050001000200000000000100030001000600010008000100040000000a00010004000100070001000100010000000100040001000200000004000100020001000400010002000000040001000500010002000100000001,
  0x1000100040001000600010003000000040001000000010002000100040001000300000003000100040001000200000004000100000001000400010002000000040001000000010007000100090001000300000000000100010001000a000100030000000000010001000100060001000b000100040000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneL_mid : List Clause := [[[[-1, 1]]], [[[-2, -1, 1]]], [[[1, 2, -1]]]]
def layL_mid : List (Place Form) := [(0, [-2, -1, 1], []), (0, [-1, -1, 1], [0, 1]), (0, [0, 0, 1], [0, 1])]
theorem freeL_mid0 : Refuted (freeClauses pL vA vB zoneL_mid layL_mid (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffefffffffffe]],
  [[.negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000001], [.negSucc 0xffffffffff00000000020000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff00000000000000000001], [.negSucc 0xffffffffff00000000010000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000001], [.negSucc 0xffffffffff00000000020000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000001], [.negSucc 0xffffffffff00000000010000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0xffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0xffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x300000003000100030001000400010002000000030001000000010001000100030001000300000001000100040001000700010003000000030001000300010004000100020000000300010000000100010001000200000002000100040001000800010003000000030001000d000100090001000400010001000100000001,
  0x20000000000010001000100020000000000010008000100090001000300000000000100070001000200000000000100010001000200000000000100060001000a000100030000000d000100090001000600010002000100030001000000010001000100050001000300000002000100030001000100010004000100060001,
  0x100010004000100020000000300010000000100030001000200000000000100050001000700010003000000000001000100010002000100030000000000010007000100080001000300000000000100060001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_mid1 : Refuted (freeClauses pL vA vB zoneL_mid layL_mid (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffefffffffffe]],
  [[.negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x1000000000000000000000000000001], [.negSucc 0x1000000000000000000010000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffff00000000000000000001], [.negSucc 0x1000000000000000000010000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x1000000000000000000010000000001], [.negSucc 0x1000000000000000000010000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffff00000000010000000001], [.negSucc 0x1000000000000000000010000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x1000000000000000000010000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x900010003000000000001000300010002000000000001000500010008000100030000000f0001000000010002000100020000000000010004000100020000000c0001000700010003000100000001000400010006000100030000000300010002000100040001000500010003000000030001000500010001000100000001,
  0x10001000400010002000000030001000000010002000100020000000000010004000100020000000000010001000100070001000300000000000100030001000200000000000100010001000200000000000100060001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_mid2 : Refuted (freeClauses pL vA vB zoneL_mid layL_mid (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffefffffffffe]],
  [[.negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000001], [.negSucc 0xffffffffff00000000020000000002], [.ofNat 0x100000000000000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000001], [.negSucc 0xffffffffff00000000020000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000001], [.negSucc 0xffffffffff00000000020000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff00000000020000000001], [.negSucc 0xffffffffff00000000020000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000020000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x1000100040001000600010003000000030001000300010004000100020000000300010000000100010001000300010003000000000001000200010007000100030000000000010004000100020000000000010005000100020000000000010003000100020000000d00010003000100090001000500010001000100000001,
  0x6000100030000000000010004000100020000000000010001000100020001000300000002000100000001000600010007000100030000000000010005000100020000000000010001000100020000000000010004000100020000000d00010009000100030001000000010001000100050001000300000002000100030001,
  0x1000100040001000500010006000100040000000300010000000100050001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_mid3 : Refuted (freeClauses pL vA vB zoneL_mid layL_mid (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffefffffffffe]],
  [[.negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000001], [.negSucc 0xffffffffff00000000010000000002], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffff00000000000000000001], [.negSucc 0x1000000000000000000010000000002], [.ofNat 0x1000000000000000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffff00000000010000000001], [.negSucc 0xffffffffff00000000010000000002], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffff00000000010000000001], [.negSucc 0x1000000000000000000010000000002], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0xffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0xffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]]],
  [
  0x1000100010002000000000001000300010006000100030000000f00010003000100000001000200010002000000000001000400010002000000000001000100010007000100030000000000010005000100020000000b0001000300010002000100040001000500010003000000030001000400010001000100000001,
  0x1000100040001000600010003000000030001000000010002000100020000000000010004000100020000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneL_edge : List Clause := [[[[-1, 1]]], [[[-2, -2, 1]]], [[[2, 2, -1]]]]
def layL_edge : List (Place Form) := [(0, [-1, 1], []), (3, [0, 1], [0, 0, 1]), (1, [0, 1], [1, 1])]
theorem freeL_edge0 : Refuted (freeClauses pL vA vB zoneL_edge layL_edge (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffdfffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]]],
  [
  0x8000100030000000f000100060001000300010000000100040001000200000003000100010001000400010006000100070001000400000003000100030001000400010002000000030001000000010001000100030001000300000002000100040001000700010003000000030001000f0001000400010001000100000001,
  0x10001000400010002000000030001000000010002000100020000000000010004000100060001000700010004000000000001000100010002000000000001000600010007000100080001000400000000000100050001000200000000000100010001000200000000000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_edge1 : Refuted (freeClauses pL vA vB zoneL_edge layL_edge (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffdfffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x10000000000ffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]]],
  [
  0x10002000100080001000900020004000000000001000500010002000000090001000000010001000100020000000000010004000100020000000c000100070001000300010000000100040001000500010006000100040000000300010002000100040001000600010003000000030001000500010001000100000001,
  0x100010004000100020000000300010000000100020001000200000000000100040001000200000000000100010001000600010007000100040000000000010006000100020000000000010001000100020001000300000002000100000001000600010009000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_edge2 : Refuted (freeClauses pL vA vB zoneL_edge layL_edge (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffdfffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0x100000000000000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0x100000000000000000000fffffffffdfffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x100000000000000000000fffffffffefffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]]],
  [
  0x20000000000010001000100020000000000010003000100020000000f000100030001000000010004000100020000000300010000000100020001000600010007000100040000000000010004000100020000000000010001000100020000000000010003000100020000000f000100030001000500010001000100000001,
  0x10001000400010005000100060002000400000003000100000001000500010006000100070001000400000000000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_edge3 : Refuted (freeClauses pL vA vB zoneL_edge layL_edge (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffdfffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0x1000000000000000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]]],
  [
  0x1000100020000000000010005000100020000000000010002000200060001000700010004000000000001000400010002000000090001000000010001000200050001000600010004000000000001000500010002000000070001000300010002000100040001000600010003000000030001000400010001000100000001,
  0xd00010007000100000001000200010007000100080001000400000000000100040001000700010008000200040000000f000100000001000400010002000000000001000100010006000100070001000400000000000100030001000200000009000100030001000000010002000100010001000500010004000000000001,
  0x300010000000100060001000200000000000100010001000900010003000000000001000200010002000000000001000300010008000100090001000400000000000100080001000200000000000100010001000400010003000000020001000000010001000100020000000000010006000100090001000a000200040000,
  0x10001000400010006000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneL_far : List Clause := [[[[-1, 1]]], [[[-3, -2, 1]]]]
def layL_far : List (Place Form) := [(0, [-1, 1], [0, 1]), (1, [], [-1, 1]), (2, [1, -1, 1], []), (3, [0, 1], [1, -1, 1])]
theorem freeL_far0 : Refuted (freeClauses pL vA vB zoneL_far layL_far (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffe0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffe0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffff0000000001ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffeffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]]],
  [
  0x600010007000100040000000000010001000100080001000300000000000100050001000700010008000100040000000000010006000100080001000300000000000100040001000800010003000000120001000000010001000100020000000000010003000100020000000a000100020001000400010001000100000001,
  0x20000000200010000000100020001000100010005000100060001000500000000000100010001000200000000000100050001000200000000000100020001000200000000000100020001000600020003000000030001000000010001000100020000000000010003000100020000000a0001000200010000000100020001,
  0x1000100040001000500010006000100040000000200010003000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_far1 : Refuted (freeClauses pL vA vB zoneL_far layL_far (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000ffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffe0000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffe0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000001ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]]],
  [
  0x100030002000500010008000100040000000e000100020001000d000100060001000000010004000100020000000200010000000100020001000200000000000100040001000200000000000100050001000200000000000100030001000600010007000100040000000e000100020001000700010001000100000001,
  0x3000100040001000700010003000000020001000000010004000100060001000700010004000000020001000000010002000100040003000300000003000100040001000200000002000100000001000100010004000100030000000000010002000100020000000000010004000100020000000000010005000100020000,
  0x1000100040001000200000002000100000001000100010003000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_far2 : Refuted (freeClauses pL vA vB zoneL_far layL_far (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000000fffffffffe0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffe0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000000ffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffff0000000001ffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff0000000000fffffffffe], [.negSucc 0xffffffffff0000000001ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff0000000000fffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffff]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]]],
  [
  0x3000000000001000200010002000000000001000100010002000000000001000500010008000100090001000400000000000100020001000200000000000100040001000200000012000100000001000500010008000100030000000000010003000100020000000b000100020001000a0001000400010001000100000001,
  0x2000000020001000000010004000100020000000200010001000100040001000600010007000100040000000200010000000100050001000800010003000000000001000400010007000100080001000400000000000100010001000200000000000100030001000200000012000100020001000000010001000100030002,
  0x1000100040001000500010006000100040000000200010003000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeL_far3 : Refuted (freeClauses pL vA vB zoneL_far layL_far (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffeffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffe0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffe0000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffeffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000001ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffe], [.negSucc 0xffffffffffffffffffff0000000001ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff0000000000fffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]]],
  [
  0x100040001000700010008000100040000000e00010006000100020001000000010002000100020000000000010004000100020000000000010001000200050001000600010004000000000001000500010002000000060001000200010002000100040001000600010003000000020001000300010001000100000001,
  0x200010002000000000001000400010002000000000001000100010006000100070001000400000000000100060001000800020003000000000001000100010009000100030000000000010006000100020000000000010002000100020000000000010005000100020000000f000100000001000100010008000100030000,
  0x1000100040001000200000002000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_wide4 : List Clause := [[[[-1, 0, 1]]], [[[-2, 1, -2]]]]
def layT_wide4 : List (Place Form) := [(0, [], [-1, 0, 1]), (1, [1, 2, -1], []), (2, [0, 0, 1], [1, 2, -1]), (3, [-1, 0, 1], [0, 0, 1])]
theorem freeT_wide40 : Refuted (freeClauses pT vA vB zoneT_wide4 layT_wide4 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x1ffffffffff0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0xffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0x10000000000fffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000000fffffffffdffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000000fffffffffdffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000001fffffffffdffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0xffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffe00000000000000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffe00000000010000000000], [.negSucc 0xffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x20001000200000000000100040001000200000000000100050001000800010003000000000001000300010007000200080003000400000007000100020001000f0001000000010004000100050002000600040004000000020001000200010004000100050002000600030004000000020001000300010001000100000001,
  0x100050001000200000000000100020002000100010005000200060001000500000000000100030001000200010005000100060001000500000004000100020001000000010001000100020000000300010004000100070001000300000002000100000001000400010006000200070003000400000002000100000001,
  0x10002000100020000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide41 : Refuted (freeClauses pT vA vB zoneT_wide4 layT_wide4 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x1ffffffffff0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffff00000000020000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffff00000000010000000000], [.negSucc 0xffffffffffffffffffff00000000010000000001]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0xffffffffffffffffffff00000000020000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe00000000010000000000], [.negSucc 0xffffffffffffffffffff00000000010000000001]],
  [[.ofNat 0x10000000000fffffffffdfffffffffe], [.negSucc 0x10000000000fffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000000fffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0x10000000000fffffffffdfffffffffe], [.negSucc 0x10000000001fffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000001fffffffffdffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffe00000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]]],
  [
  0x4000100060002000700030004000000020001000000010001000100020000000000010003000200020001000500020007000100050000000000010004000100030001000500010007000100050000000000010006000100020000000000010003000100020000000800010002000100070001000300010001000100000001,
  0x600030004000000020001000000010005000100070001000300000000000100040001000600020007000300040000000000010001000100020000000000010003000100020000000b000100020001000000010004000100060001000300000002000100010001000400010006000200070004000400000002000100030001,
  0x100010004000100050002],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide42 : Refuted (freeClauses pT vA vB zoneT_wide4 layT_wide4 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x1ffffffffff0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000000ffffffffffffffffffff], [.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0x10000000000fffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0x100000000000000000000fffffffffdfffffffffe], [.negSucc 0x100000000000000000000fffffffffdffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000000fffffffffdffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000000fffffffffdfffffffffe], [.negSucc 0x100000000000000000001fffffffffdffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000001fffffffffdffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff00000000010000000000], [.negSucc 0xffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffe00000000000000000000], [.negSucc 0xffffffffff00000000020000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffe00000000010000000000], [.negSucc 0xffffffffff00000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x50001000800010009000200040000000c000100000001000100010008000100030000000000010004000100070002000800030004000000070001000f000100020001000000010004000100050001000600020004000000020001000200010004000100050001000600010004000000020001000400010001000100000001,
  0x10001000400010002000000020001000000010002000100020000000000010004000100020000000000010001000100060002000700030004000000000001000600010008000200030000000000010001000100020000000000010006000100020000000000010002000100080001000900020004000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide43 : Refuted (freeClauses pT vA vB zoneT_wide4 layT_wide4 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x1ffffffffff0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0xffffffffffffffffffff00000000020000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffff00000000010000000000], [.negSucc 0xffffffffffffffffffff00000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe00000000000000000000], [.negSucc 0xffffffffffffffffffff00000000020000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe00000000010000000000], [.negSucc 0xffffffffffffffffffff00000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0xfffffffffffffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000000fffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000000fffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000001fffffffffdffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdfffffffffe], [.negSucc 0x100000000000000000000ffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0xffffffffff00000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffe00000000000000000000], [.negSucc 0xffffffffff00000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffe00000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]]],
  [
  0x200000000000100060001000800010003000000000001000500010007000200080003000400000000000100010001000800010003000000000001000400010008000100030000000b000100120001000200010000000100040001000200000002000100020001000400010002000000020001000300010001000100000001,
  0x1000100040001000500020006000300040000000200010000000100050001000200000000000100040001000200000000000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_tall4 : List Clause := [[[[-1, 1]]], [[[-3, -6, 1]]]]
def layT_tall4 : List (Place Form) := [(0, [], [-1, 1]), (1, [1, 1], []), (2, [0, 0, 1], [1, 1]), (3, [-1, 1], [0, 0, 1])]
theorem freeT_tall40 : Refuted (freeClauses pT vA vB zoneT_tall4 layT_tall4 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffff9fffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffeffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffefffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x30000000000010002000100050001000300000003000100040001000200000002000100000001000100010005000100030000000200010004000100090001000300000002000100070001001200010000000100010001000300020003000000020001000400010002000000020001000a0001000300010001000100000001,
  0x1000100070001000300000000000100030001000700010003000000090001000200010000000100040001000600020003000000020001000100010004000100060001000700050004000000020001000000010001000100020000000300010004000100070001000800050004000000020001000000010002000100040002,
  0x200010008000100030000000000010004000100020000000000010006000100020000000000010008000100020000000000010007000100090001000a0005000400000000000100040001000200000000000100010001000a0001000300000012000100000001000500010009000100030000000700010005000100000001,
  0x4000000000001000300060006000500070001000400000000000100060001000200000000000100010001000300010006000100040000000000010004000100020000000a00010004000100020001000000010005000100020000000000010006000100020000000000010005000100070001000800050004000000000001,
  0x10002000600050005000600010004000000000001000500010002000000000001000200010001000100050001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall41 : Refuted (freeClauses pT vA vB zoneT_tall4 layT_tall4 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffff9fffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0x10000000000fffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0x10000000000fffffffffeffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0x10000000000ffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]]],
  [
  0x200010007000100030000000000010001000100080001000300000000000100050001000200000000000100060001000200000000000100040001000700010008000500040000000e000100000001000500010002000000000001000300010006000100070005000400000008000100020001000600010001000100000001,
  0x100010004000100020000000200010000000100010001000300010003000000030001000400010007000100030000000200010000000100040001000200000002000100020001000400010002000000020001000b000100000001000400010005000100060005000400000002000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall42 : Refuted (freeClauses pT vA vB zoneT_tall4 layT_tall4 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffff9fffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0x100000000000000000000ffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0xffffffffff0000000000ffffffffff], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffeffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0x100000000000000000000fffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffffffffffffeffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffefffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0x100000000000000000000fffffffffeffffffffff]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0x1000000000000000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000], [.negSucc 0x1000000000000000000010000000001], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffff00000000000000000000], [.negSucc 0x1000000000000000000000000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x60001000400000000000100040001000300010005000100040000000c000100020001000000010001000100050002000300000002000100040001000900020003000000020001000b0001001200010000000100010001000300010003000000020001000400010002000000020001000a0001000400010001000100000001,
  0x4000100060001000700050004000000020001000000010001000100020000000300010004000100070001000800050004000000020001000000010002000100040001000300000000000100020001000200000000000100070001000200000000000100040006000500050009000100040000000000010004000100050001,
  0xa0005000400000000000100040001000200000000000100010001000a0001000300000012000100000001000500010009000100030000000c00010006000100000001000100010007000100030000000000010003000100070001000300000011000100020001000000010004000100060001000300000002000100010001,
  0x4000000020001000000010005000100020000000000010001000100070001000800060004000000000001000500010007000100080005000400000000000100020001000200000000000100020001000200000000000100060001000800010009000500040000000000010008000100020000000000010007000100090001,
  0x10001000400010005000100060005],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall43 : Refuted (freeClauses pT vA vB zoneT_tall4 layT_tall4 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffff9fffffffffd]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0xfffffffffefffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffefffffffffe], [.negSucc 0x10000000000fffffffffeffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0xffffffffffffffffffff0000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffefffffffffe], [.negSucc 0x1000000000000000000000000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffe], [.negSucc 0xffffffffffffffffffffffffffffffffffffffff]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xffffffffffffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000], [.negSucc 0xffffffffffffffffffff0000000001], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffff0000000000], [.negSucc 0x10000000000ffffffffff0000000001], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]]],
  [
  0x700050004000000020001000000010006000100080001000300000000000100040001000200000000000100050001000200000000000100030001000700010008000500040000000e000100020001000600010000000100040001000200000002000100020001000400010002000000020001000300010001000100000001,
  0x100010004000100060001000300000002000100000001000100010003000100030000000000010005000100020000000000010004000100020000000000010001000100070001000800050004000000000001000300010007000100080005000400000012000100020001000000010004000100060001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_eq : List Clause := [[[[-1, 1]]], [[[0, -1, 1]]], [[[0, 1, -1]]]]
def layT_eq : List (Place Form) := [(0, [], [-1, 1]), (0, [0, 0, 1], [0, 2])]
theorem freeT_eq0 : Refuted (freeClauses pT vA vB zoneT_eq layT_eq (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xffffffffff0000000000]],
  [[.negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]]],
  [
  0x3000000030001000400010002000000030001000000010004000100050001000300000003000100020001000200010004000100070001000300000003000100090001000000010004000100060002000300000003000100000001000300010005000100070001000400000002000100030001000400010001000100000001,
  0x1000200010006000100030000000000010005000100020000000000010002000100010001000500010004000000000001000100010004000100030000000200010005000100030001000000010001000100020001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_eq1 : Refuted (freeClauses pT vA vB zoneT_eq layT_eq (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xffffffffff0000000000]],
  [[.negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x5000100020000000800010002000100060001000300010000000100040001000500010006000100040000000300010000000100020001000200000000000100010001000500010008000100040000000200010000000100010001000200000000000100030001000200000008000100030001000400010001000100000001,
  0x1000100040001000600010003000000030001000000010005000100070002000300000000000100040001000700010003000000000001000100010006000100030000000000010004000100020000000000010001000100060001000900010004000000000001000300010002000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_eq2 : Refuted (freeClauses pT vA vB zoneT_eq layT_eq (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xffffffffff0000000000]],
  [[.negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0x100000000000000000000ffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]]],
  [
  0x2000100030000000300010004000100020000000300010000000100040001000500010003000000030001000200010002000100040001000700010003000000030001000900010000000100040001000600010003000000030001000000010003000100050001000300000002000100030001000500010001000100000001,
  0x10001000400010005000100030000000300010000000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_eq3 : Refuted (freeClauses pT vA vB zoneT_eq layT_eq (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xffffffffff0000000000]],
  [[.negSucc 0xfffffffffeffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x3000100000001000100010002000000000001000400010005000100030000000200010003000100000001000400010002000000030001000200010004000100060001000700010004000000030001000900010000000100040001000200000003000100020001000400010002000000030001000400010001000100000001,
  0x10001000400010006000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_wide2 : List Clause := [[[[-1, 0, 1]]], [[[-1, 1, -1]]], [[[1, -2, 3]]]]
def layT_wide2 : List (Place Form) := [(0, [], [0, 0, 1]), (2, [0, 0, 1], [0, 2, -1])]
theorem freeT_wide20 : Refuted (freeClauses pT vA vB zoneT_wide2 layT_wide2 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0xffffffffff0000000000]],
  [[.ofNat 0x2fffffffffe0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000001fffffffffe0000000000]]],
  [
  0x3000100070001000800010004000000090001000300010000000100040001000600010007000100040000000300010002000100040001000600010003000000030001000600010000000100040001000500010006000100040000000300010002000100040001000500010003000000030001000500010001000100000001,
  0x1000100040001000200000003000100000001000100010002000000000001000100010006000100030000000200010000000100040001000200000000000100010001000700010003000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide21 : Refuted (freeClauses pT vA vB zoneT_wide2 layT_wide2 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0xffffffffff0000000000]],
  [[.ofNat 0x2fffffffffe0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x5000200060001000400000003000100030001000400010002000000030001000000010004000100060001000300000003000100000001000200010002000000000001000400010006000200070001000400000000000100010001000200000000000100030001000200000008000100030001000400010001000100000001,
  0x1000100040001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide22 : Refuted (freeClauses pT vA vB zoneT_wide2 layT_wide2 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0xffffffffff0000000000]],
  [[.ofNat 0x2fffffffffe0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000001fffffffffe0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000001fffffffffe0000000000]]],
  [
  0x9000100040000000900010003000100070001000000010004000100060001000700010004000000030001000200010004000100060001000300000003000100050001000000010004000100050002000600020004000000030001000200010004000100050002000600010004000000030001000400010001000100000001,
  0x1000400010002000000030001000000010001000100080001000300000000000100020001000200000000000100070001000a0001000300000000000100050001000a0001000b000100040000000a00010002000100000001000400010002000000000001000500010008000100030000000000010003000100080001,
  0x1000100040001000200000003000100000001000100010002000000000001000200010002000000000001000100010006000100030000000200010000000100040001000200000000000100010001000800010003000000000001000300010008000100090001000400000009000100030001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide23 : Refuted (freeClauses pT vA vB zoneT_wide2 layT_wide2 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0xffffffffff0000000000]],
  [[.ofNat 0x2fffffffffe0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x100010004000100050002000600010004000000030001000300010004000100020000000300010000000100040001000200000003000100020001000400010002000000030001000400010001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_mid2 : List Clause := [[[[-1, 1]]], [[[-1, -1, 1]]], [[[-1, 2, -1]]]]
def layT_mid2 : List (Place Form) := [(0, [0, -1, 1], [-1, 1]), (2, [0, 1], [0, 1])]
theorem freeT_mid20 : Refuted (freeClauses pT vA vB zoneT_mid2 layT_mid2 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff]],
  [[.negSucc 0xfffffffffe0000000000]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000030000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x3000100000001000100010002000000030001000400010007000100030000000300010000000100040001000600010003000000030001000200010004000100020000000300010006000100000001000400010005000100030000000300010002000100040001000200000003000100050001000200010001000100000001,
  0x10001000400010006000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_mid21 : Refuted (freeClauses pT vA vB zoneT_mid2 layT_mid2 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff]],
  [[.negSucc 0xfffffffffe0000000000]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0x10000000000fffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]]],
  [
  0x7000100090001000500000000000100030001000900010003000000000001000200020003000100090001000400000008000100000001000100010002000200080001000400000000000100010001000800010003000000040001000000010004000100020000000b00010006000100030001000200010001000100000001,
  0x2000100050001000600010004000000000001000400010005000100060001000400000000000100010001000200000000000100030001000200000000000100050001000200000000000100010001000200010004000100080001000500000000000100010001000200010003000100040000000000010002000100030001,
  0x1],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_mid22 : Refuted (freeClauses pT vA vB zoneT_mid2 layT_mid2 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff]],
  [[.negSucc 0xfffffffffe0000000000]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000030000000000], [.ofNat 0x100000000000000000000ffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x1000200010006000100030000000000010001000100020000000000010005000100070001000300000000000100020001000200000000000100040001000600010003000000090001000000010001000100050001000300000000000100030001000200000005000100030001000200010001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_mid23 : Refuted (freeClauses pT vA vB zoneT_mid2 layT_mid2 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffeffffffffff]],
  [[.negSucc 0xfffffffffe0000000000]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]]],
  [
  0x1000200010007000100080001000400000009000100000001000200010002000000000001000400010002000000000001000600010002000000000001000100010008000200030000000000010005000100020000000b000100070001000000010003000100020000000a000100030001000200010001000100000001,
  0x100020001000500010006000100040000000000010004000100050001000600010004000000000001000300010002000000000001000100010002000000000001000600010002000000000001000300010008000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_double2 : List Clause := [[[[-1, 1]]], [[[0, -2, 1]]], [[[1, 2, -1]]]]
def layT_double2 : List (Place Form) := [(0, [0, 1], [-1, 1]), (1, [0, 1], [0, 0, 1])]
theorem freeT_double20 : Refuted (freeClauses pT vA vB zoneT_double2 layT_double2 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffe0000000000]],
  [[.negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0xffffffffffffffffffffffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffffffffffffeffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x300010000000100050001000200000000000100040001000600010007000100040000000000010001000100020000000000010003000100020000000b000100030001000000010004000100060001000300000003000100000001000300010005000100070001000400000002000100030001000400010001000100000001,
  0x10002000200050001000600010004000000000001000500010002000000000001000100010002000000000001000300010002000000000001000100010004000100030003000600040005000000000001000100010002000100030000000200010000000100040001000200000009000100050001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_double21 : Refuted (freeClauses pT vA vB zoneT_double2 layT_double2 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffe0000000000]],
  [[.negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]]],
  [
  0x30001000000010002000100020000000000010001000100020000000000010005000100020000000000010006000100080002000300000000000100040001000700010008000100040000000b0001000000010005000100070001000300000000000100030001000200000007000100030001000400010001000100000001,
  0x3000100020000000000010001000100020000000000010006000100020000000000010002000100090001000300000000000100050001000800010009000100040000000b00010000000100010001000200000000000100040001000200000007000100060001000300010000000100040001000500010006000100040000,
  0x100010004000100060001000300000003000100000001000500010007000200030000000000010004000100070001000300000000000100010001000600010003000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_double22 : Refuted (freeClauses pT vA vB zoneT_double2 layT_double2 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffe0000000000]],
  [[.negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000000ffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x100000000000000000000ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]]],
  [
  0x300010002000100040001000700010003000000030001000a000100000001000400010002000000030001000000010003000100020000000000010005000100020000000000010001000100060001000800010004000000000001000400010008000100030000000800010002000100030001000500010001000100000001,
  0x1000100040001000500010006000100040000000300010000000100010001000200000000000100060001000200000000000100040001000700010008000100040000000000010001000100020000000000010003000100020000000b00010003000100000001000400010007000100030000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_double23 : Refuted (freeClauses pT vA vB zoneT_double2 layT_double2 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffe0000000000]],
  [[.negSucc 0xfffffffffdfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xffffffffffffffffffffffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0x10000000000000000000000000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffe0000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000], [.negSucc 0x10000000000000000000000000000010000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000], [.negSucc 0x10000000000000000000000000000000000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]]],
  [
  0x1000100010002000000030001000400010002000000030001000000010004000100060001000700010004000000030001000200010004000100060001000700010004000000030001000b0001000000010004000100050001000300000003000100020001000400010002000000030001000700010001000100000001,
  0x10001000400010002000000030001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_tall2 : List Clause := [[[[-1, 1]]], [[[-1, -3, 1]]], [[[1, 4, -1]]]]
def layT_tall2 : List (Place Form) := [(0, [0, 1], [0, 2]), (2, [0, -1, 1], [])]
theorem freeT_tall20 : Refuted (freeClauses pT vA vB zoneT_tall2 layT_tall2 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffcffffffffff]],
  [[.negSucc 0xfffffffffbfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000030000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]]],
  [
  0x3000100030001000400010002000000030001000000010004000100020000000300010001000100040001000200000003000100030001000400010006000100070001000400000003000100000001000100010002000100030000000200010002000100040001000200000003000100090001000500010001000100000001,
  0x1000100040001000500010006000100040000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall21 : Refuted (freeClauses pT vA vB zoneT_tall2 layT_tall2 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffcffffffffff]],
  [[.negSucc 0xfffffffffbfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]]],
  [
  0x300000000000100010001000700010008000100040000000000010005000100080001000300000000000100060001000700010008000100040000000000010004000100020000000700010000000100010001000200000000000100030001000600010007000100040000000b000100030001000a00010001000100000001,
  0x10001000400010006000200030000000300010003000100040001000200000003000100000001000400010002000000030001000000010002000100070001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall22 : Refuted (freeClauses pT vA vB zoneT_tall2 layT_tall2 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffcffffffffff]],
  [[.negSucc 0xfffffffffbfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000030000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]]],
  [
  0x2000000030001000400010008000100090001000400000003000100000001000100010003000100030000000200010004000100020000000300010009000100020001000000010001000100020001000400010004000000020001000200010004000100070001000300000003000100080001000500010001000100000001,
  0x1000100040001000500010006000100040000000300010003000100040001000200000003000100000001000400010002000000030001000100010004000100020000000300010000000100020001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall23 : Refuted (freeClauses pT vA vB zoneT_tall2 layT_tall2 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffcffffffffff]],
  [[.negSucc 0xfffffffffbfffffffffe]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]]],
  [
  0x2000100030001000400000003000100040001000700010003000000030001000000010004000100060001000700010004000000030001000200010004000100020000000300010007000100000001000400010002000000030001000200010004000100050001000600010004000000030001000b00010001000100000001,
  0x10001000400010006000100030000000300010000000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_wide3x : List Clause := [[[[-1, 0, 1]]], [[[-1, 1, -2]]], [[[1, -1, 2]]]]
def layT_wide3x : List (Place Form) := [(0, [], [0, 0, 1]), (0, [], [0, 2]), (2, [0, 0, 1], [1, 0, 2])]
theorem freeT_wide3x0 : Refuted (freeClauses pT vA vB zoneT_wide3x layT_wide3x (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x1ffffffffff0000000000]],
  [[.ofNat 0x1ffffffffff0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffcffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffdffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffdffffffffffffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]]],
  [
  0x800020004000000030001000d000100000001000400010006000100070002000400000003000100020001000400010006000100070001000400000003000100060001000000010004000100050001000600020004000000030001000200010004000100050001000600010004000000030001000500010001000100000001,
  0x100010001000200000000000200010001000600010003000000020001000000010004000100020000000000010001000100080001000900020004000000000001000300010008000100090001000400000009000100030001000000010004000100070001000800010004000000030001000200010004000100070001,
  0x10001000400010002000000030001000000010001000100020000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide3x1 : Refuted (freeClauses pT vA vB zoneT_wide3x layT_wide3x (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x1ffffffffff0000000000]],
  [[.ofNat 0x1ffffffffff0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffd0000000001ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffd0000000000fffffffffe], [.negSucc 0xfffffffffffffffffffd0000000000ffffffffff]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffe0000000001ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffd0000000000fffffffffe], [.negSucc 0xfffffffffffffffffffe0000000000ffffffffff]]],
  [
  0x600030004000000030001000300010004000100020000000300010000000100040001000600010003000000030001000000010002000100060002000700010004000000000001000400010007000200030000000000010001000100020000000000010003000100020000000c000100030001000400010001000100000001,
  0x100010004000100050002],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide3x2 : Refuted (freeClauses pT vA vB zoneT_wide3x layT_wide3x (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x1ffffffffff0000000000]],
  [[.ofNat 0x1ffffffffff0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffdfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffdffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffdffffffffffffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffdfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffffffffffffff]]],
  [
  0x40000000d0001000300010007000100000001000400010006000100070002000400000003000100020001000400010006000100070001000400000003000100050001000000010004000100050002000600040004000000030001000200010004000100050002000600030004000000030001000400010001000100000001,
  0x90001000a000200040000000e00010000000200010001000200010003000000020001000000010005000100020000000000010006000100090001000a000200040000000000010004000100090001000a00010004000000090001000000010005000100080001000900010004000000000001000300010008000100090002,
  0x1000400010002000000000001000100010008000100090002000400000000000100030001000800010009000100040000000900010003000100000001000400010002000000030001000000010007000100020000000000010001000100020000000000010006000100090001000a0001000400000000000100040001,
  0x100010004000100020000000300010000000100010001000200000000000100020001000200000000000100060001000200000000000200010001000200010003000000020001000000010002000100090001000a000100040000000000010004000100090001000a000200040000000d0001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide3x3 : Refuted (freeClauses pT vA vB zoneT_wide3x layT_wide3x (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x1ffffffffff0000000000]],
  [[.ofNat 0x1ffffffffff0000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffdffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffe0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffd0000000001ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffd0000000000fffffffffe], [.negSucc 0xfffffffffffffffffffd0000000000ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0xfffffffffffffffffffcfffffffffffffffffffe], [.negSucc 0xfffffffffffffffffffe0000000001ffffffffff]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffd0000000000fffffffffe], [.negSucc 0xfffffffffffffffffffe0000000000ffffffffff]]],
  [
  0x100010004000100050002000600030004000000030001000300010004000100020000000300010000000100040001000200000003000100020001000400010002000000030001000400010001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_wide3 : List Clause := [[[[-1, 0, 1]]], [[[-2, 2, -3]]], [[[0, -1, 2]]]]
def layT_wide3 : List (Place Form) := [(0, [], [-2, 2, -3]), (0, [0, 0, 1], [-1, 2, -2]), (2, [], [0, 2, -1])]
theorem freeT_wide30 : Refuted (freeClauses pT vA vB zoneT_wide3 layT_wide3 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x2fffffffffe0000000001]],
  [[.ofNat 0x1ffffffffff0000000000]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0x100000000000000000002fffffffffe0000000001], [.negSucc 0x100000000000000000002fffffffffe0000000002]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000002fffffffffe0000000001], [.negSucc 0x100000000000000000003fffffffffe0000000002]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000001fffffffffe0000000001], [.negSucc 0x100000000000000000002fffffffffe0000000002]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x100000000000000000001fffffffffe0000000001], [.negSucc 0x100000000000000000003fffffffffe0000000002]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0x100000000000000000001fffffffffe0000000000], [.negSucc 0x100000000000000000001fffffffffe0000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000001fffffffffe0000000000], [.negSucc 0x100000000000000000002fffffffffe0000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000000fffffffffe0000000000], [.negSucc 0x100000000000000000001fffffffffe0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0x100000000000000000000fffffffffe0000000000], [.negSucc 0x100000000000000000002fffffffffe0000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000001fffffffffe0000000000]]],
  [
  0x100050001000700030008000200040000000a00010000000100020001000600010007000100040000000000010004000100060003000700020004000000090001000000010001000100050003000600020004000000000001000300010005000100060001000400000005000100030001000200010001000100000001,
  0x100020001000500020003000000000001000100010002000000000001000100010002000000000001000100010002000000000001000700010002000000000001000400010008000300090002000400000000000100060001000800010009000100040000000d00010000000100030001000700010008000100040000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide31 : Refuted (freeClauses pT vA vB zoneT_wide3 layT_wide3 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x2fffffffffe0000000001]],
  [[.ofNat 0x1ffffffffff0000000000]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x100000000000000000002fffffffffe0000000001], [.negSucc 0x10000000000000000000300000000000000000002]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x100000000000000000002ffffffffff0000000001], [.negSucc 0x100000000000000000002ffffffffff0000000002]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0x100000000000000000001fffffffffe0000000001], [.negSucc 0x10000000000000000000300000000000000000002]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0x100000000000000000001ffffffffff0000000001], [.negSucc 0x100000000000000000002ffffffffff0000000002]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x100000000000000000001fffffffffe0000000000], [.negSucc 0x10000000000000000000200000000000000000001]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x100000000000000000001ffffffffff0000000000], [.negSucc 0x100000000000000000001ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0x100000000000000000000fffffffffe0000000000], [.negSucc 0x10000000000000000000200000000000000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0x100000000000000000000ffffffffff0000000000], [.negSucc 0x100000000000000000001ffffffffff0000000001]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x100020001000500040006000200040000000000010004000100060001000300000000000100010001000200000000000100030001000200000008000100030001000200010001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide32 : Refuted (freeClauses pT vA vB zoneT_wide3 layT_wide3 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x2fffffffffe0000000001]],
  [[.ofNat 0x1ffffffffff0000000000]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0x100000000000000000003fffffffffe0000000001], [.negSucc 0x100000000000000000003fffffffffe0000000002]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000002fffffffffe0000000001], [.negSucc 0x100000000000000000003fffffffffe0000000002]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000002fffffffffe0000000001], [.negSucc 0x100000000000000000003fffffffffe0000000002]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x100000000000000000001fffffffffe0000000001], [.negSucc 0x100000000000000000003fffffffffe0000000002]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0x100000000000000000002fffffffffe0000000000], [.negSucc 0x100000000000000000002fffffffffe0000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000001fffffffffe0000000000], [.negSucc 0x100000000000000000002fffffffffe0000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0x100000000000000000001fffffffffe0000000000], [.negSucc 0x100000000000000000002fffffffffe0000000001]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0x100000000000000000000fffffffffe0000000000], [.negSucc 0x100000000000000000002fffffffffe0000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000001fffffffffe0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000001fffffffffe0000000000]]],
  [
  0x100050001000700010008000100040000000e00010000000100020001000600010007000100040000000000010004000100060003000700020004000000090001000000010001000100050003000600020004000000000001000300010005000100060001000400000005000100030001000200010001000100000001,
  0x100020001000500020003000000000001000100010002000000000001000100010002000000000001000100010002000000000001000700010002000000000001000400010008000300090002000400000000000100060001000800010009000100040000000d00010000000100030001000700030008000200040000],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_wide33 : Refuted (freeClauses pT vA vB zoneT_wide3 layT_wide3 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffffffffffffff]],
  [[.negSucc 0x2fffffffffe0000000001]],
  [[.ofNat 0x1ffffffffff0000000000]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x100000000000000000002fffffffffe0000000001], [.negSucc 0x10000000000000000000300000000000000000002]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x100000000000000000002ffffffffff0000000001], [.negSucc 0x100000000000000000002ffffffffff0000000002]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0x100000000000000000001fffffffffe0000000001], [.negSucc 0x10000000000000000000300000000000000000002]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0x100000000000000000001ffffffffff0000000001], [.negSucc 0x100000000000000000002ffffffffff0000000002]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0x100000000000000000001fffffffffe0000000000], [.negSucc 0x10000000000000000000200000000000000000001]],
  [[.ofNat 0xfffffffffefffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0x100000000000000000001ffffffffff0000000000], [.negSucc 0x100000000000000000001ffffffffff0000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xfffffffffeffffffffff0000000000], [.ofNat 0x100000000000000000000fffffffffe0000000000], [.negSucc 0x10000000000000000000200000000000000000001]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0x100000000000000000000ffffffffff0000000000], [.negSucc 0x100000000000000000001ffffffffff0000000001]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0x100000000000000000000ffffffffff0000000000]]],
  [
  0x100020001000200000000000100040001000500040006000300040000000000010001000100020000000000010003000100020000000c000100030001000200010001000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_mid3 : List Clause := [[[[-1, 1]]], [[[-2, -2, 1]]], [[[0, 3, -1]]]]
def layT_mid3 : List (Place Form) := [(0, [], []), (0, [1, 1], [0, 2]), (2, [2, 2], [])]
theorem freeT_mid30 : Refuted (freeClauses pT vA vB zoneT_mid3 layT_mid3 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffcffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffbfffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffd], [.negSucc 0xfffffffffffffffffffefffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffd], [.negSucc 0xfffffffffffffffffffefffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffd], [.negSucc 0xfffffffffffffffffffdfffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]]],
  [
  0x30000000000010005000100020000000000010001000100060001000700010004000000000001000400010002000000000001000600010008000100030000000000010001000100070001000800010004000000000001000500010007000100030000000d0001000900010006000100030001000200010001000100000001,
  0x10002000100020000000000010004000100060001000300000000000100010001000500010006000100040000000000010003000100070001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_mid31 : Refuted (freeClauses pT vA vB zoneT_mid3 layT_mid3 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffcffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x1000000000000000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0x10000000000fffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0x10000000000fffffffffcfffffffffe], [.negSucc 0x10000000000fffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffe], [.negSucc 0x10000000000fffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000fffffffffdfffffffffe], [.negSucc 0x10000000000fffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000000fffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000fffffffffbfffffffffd], [.negSucc 0x10000000000fffffffffdfffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffbfffffffffd], [.negSucc 0x10000000000fffffffffdfffffffffe], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0x10000000000fffffffffcfffffffffd], [.negSucc 0x10000000000fffffffffcfffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffd], [.negSucc 0x10000000000fffffffffcfffffffffe], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]]],
  [
  0x10001000800010003000000000001000600010007000100080001000400000000000100020001000700010008000200040000000000010005000100020000000b0001000000010001000100070001000300000000000100040001000600010007000100040000000f00010007000100030001000200010001000100000001,
  0x2000100050001000600010004000000000001000100010007000100030000000000010005000100060001000700010004000000000001000200010007000100030000000000010004000100020000000b00010000000100010001000500010006000200040000000000010003000100060001000700010004000000000001,
  0x1],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_mid32 : Refuted (freeClauses pT vA vB zoneT_mid3 layT_mid3 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffcffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000020000000000], [.ofNat 0x100000000000000000000ffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffe], [.negSucc 0x100000000000000000000ffffffffff], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0xffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffefffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffbfffffffffd], [.negSucc 0xfffffffffffffffffffffffffffffe], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffd], [.negSucc 0xfffffffffffffffffffefffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffd], [.negSucc 0xfffffffffffffffffffefffffffffe], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffd], [.negSucc 0xfffffffffffffffffffdfffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]]],
  [
  0x30001000700010003000000000001000500010002000000000001000100010002000000000001000400010002000000000001000600010008000100030000000000010001000100070001000800010004000000000001000500010007000100030000000d0001000900010007000100030001000200010001000100000001,
  0x1000200010005000200060003000400000000000100040001000600010003000000000001000100010002000000000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_mid33 : Refuted (freeClauses pT vA vB zoneT_mid3 layT_mid3 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffdfffffffffe]],
  [[.negSucc 0xfffffffffcffffffffff]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000100000000000000000000], [.ofNat 0x1000000000000000000000000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffe], [.negSucc 0xfffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffe], [.negSucc 0x10000000000fffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0xfffffffffffffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdfffffffffe], [.negSucc 0x10000000000fffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffbfffffffffd], [.negSucc 0xfffffffffffffffffffdfffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffbfffffffffd], [.negSucc 0x10000000000fffffffffdfffffffffe], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffd], [.negSucc 0xfffffffffffffffffffcfffffffffe], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.ofNat 0xfffffffffffffffffffcfffffffffd], [.negSucc 0x10000000000fffffffffcfffffffffe], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]]],
  [
  0x2000000000001000600010008000100090001000400000008000100070001000000010005000100060001000700010004000000000001000200010007000100030000000000010004000100020000000b00010000000100010001000200000000000100030001000200000004000100030001000200010001000100000001,
  0x100020001000500020006000200040000000000010002000100070001000800010004000000000001000100010008000100030000000000010003000100070001000800020004000000000001000500010002000000000001000200010008000100090001000400000000000100010001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

def zoneT_tall3 : List Clause := [[[[-1, 1]]], [[[-2, -4, 1]]], [[[2, 6, -1]]], [[[0, 0, 1, 0, 0, -2]]], [[[1, 0, -1, 0, 0, 2]]]]
def layT_tall3 : List (Place Form) := [(0, [0, 1], [0, 2]), (0, [0, -1, 1], [0, 2]), (2, [0, 0, 0, 0, 0, 1], [])]
theorem freeT_tall30 : Refuted (freeClauses pT vA vB zoneT_tall3 layT_tall3 (at0 0)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffbfffffffffe]],
  [[.negSucc 0xfffffffff9fffffffffd]],
  [[.negSucc 0x1fffffffffffffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x1ffffffffffffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000030000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffffffffffffe0000000000]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffdffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000000000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]]],
  [
  0x1000100020002000300020004000000020001000300010001000100040001000800010009000200040000000500010003000100040001000200000005000100000001000100020002000200040001000400000002000100020001000400010002000000050001000b0001000f000100070001000400010001000100000001,
  0x10001000400010006000100070002000400000005000100030001000400010002000000050001000000010004000100020000000500010001000100040001000200000005000100030001000400010007000100080002000400000005000100000001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall31 : Refuted (freeClauses pT vA vB zoneT_tall3 layT_tall3 (at0 1)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffbfffffffffe]],
  [[.negSucc 0xfffffffff9fffffffffd]],
  [[.negSucc 0x1fffffffffffffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x1ffffffffffffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x10000000000fffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0x10000000000fffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xffffffffffffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.negSucc 0xfffffffffffffffffffeffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.negSucc 0xfffffffffffffffffffeffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]]],
  [
  0x1000500010009000100030000000000010006000100080001000900030004000000000001000400010002000000090001000000010001000200060002000800010009000400050000000300010000000200030002000600010007000100080002000500000011000100050001000a0001000400010001000100000001,
  0x100050001000800010003000000000001000400010008000100030000000000010001000100070001000800020004000000000001000300010002000000090001000500010000000100040001000700010003000000050001000000010002000100080001000300000000000100010001000800010009000200040000,
  0x10001000400010002000000050001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall32 : Refuted (freeClauses pT vA vB zoneT_tall3 layT_tall3 (at0 2)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffbfffffffffe]],
  [[.negSucc 0xfffffffff9fffffffffd]],
  [[.negSucc 0x1fffffffffffffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x1ffffffffffffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffeffffffffffffffffffff, .negSucc 0xfffffffffffffffffffffffffffffdffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000030000000000], [.ofNat 0x100000000000000000000fffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000020000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.ofNat 0xffffffffff0000000000ffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x100000000000000000000fffffffffe0000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffdffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffefffffffffffffffffffeffffffffff], [.ofNat 0xffffffffffffffffffffffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000100000000000000000000]]],
  [
  0x200010001000400020006000100040000000f0001000200010000000100010002000200010004000200070002000500000002000100000001000100020003000200050001000700020005000000020001000e00010003000100020001000400010002000000050001000b000100070001000400010001000100000001,
  0x100040001000200000005000100010001000400010007000100080002000400000005000100030001000400010002000000050001000100010004000100020000000500010000000100020001000200000003000100040001000b0001000c000200040000000500010000000200010001000300010005000200040000,
  0x10001000400010006000100070002000400000005000100030001000400010002000000050001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem freeT_tall33 : Refuted (freeClauses pT vA vB zoneT_tall3 layT_tall3 (at0 3)) :=
  ⟨[
  [[.ofNat 0xffffffffff]],
  [[.ofNat 0xfffffffffbfffffffffe]],
  [[.negSucc 0xfffffffff9fffffffffd]],
  [[.negSucc 0x1fffffffffffffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0x1ffffffffffffffffffffffffffffff00000000000000000001]],
  [[.ofNat 0x1000000000000000000000000000000, .ofNat 0x10000000000000000000000000000000000000000, .negSucc 0xfffffffffffffffffffdffffffffff, .negSucc 0xfffffffffffffffffffeffffffffffffffffffff]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0xffffffffffffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffcffffffffff], [.negSucc 0x10000000000ffffffffff0000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0xfffffffffffffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffffffffffffdffffffffff], [.negSucc 0x10000000000fffffffffe0000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0xffffffffff00000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffefffffffffeffffffffff], [.negSucc 0x1000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffffffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0xffffffffff00000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffdffffffffff], [.negSucc 0x10000000000000000000000000000000000000000]],
  [[.ofNat 0xfffffffffeffffffffffffffffffff], [.negSucc 0x1000000000000000000000000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffff], [.negSucc 0xffffffffffffffffffffffffffffff0000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffffffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0xffffffffffffffffffff00000000020000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000020000000000], [.ofNat 0xfffffffffffffffffffefffffffffeffffffffffffffffffff], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0xffffffffffffffffffff00000000010000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000010000000000], [.ofNat 0xffffffffffffffffffff00000000000000000000ffffffffff], [.ofNat 0xfffffffffffffffffffeffffffffffffffffffff], [.negSucc 0x10000000000000000000000000000020000000000]],
  [[.negSucc 0xffffffffffffffffffff000000000000000000010000000000], [.ofNat 0xfffffffffffffffffffeffffffffff0000000000ffffffffff], [.ofNat 0xffffffffffffffffffff0000000000ffffffffff], [.negSucc 0x10000000000000000000000000000010000000000]]],
  [
  0x3000000050001000000010004000100080001000900020004000000050001000200010004000100020000000500010009000100000002000400020005000100070001000800020005000000050001000200020004000200060001000700010008000200050000000500010011000100030001000400010001000100000001,
  0x10001000400010008000100030000000500010000000100010001000400010005000200040000000300010004000100090001],
  by decide +kernel, by decide +kernel, by decide +kernel⟩

end Jam
