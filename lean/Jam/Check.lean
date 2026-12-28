/-!
# A small checked refutation program

A linear form `[c0, c1, ..., cm]` stands for `c0 * v0 + c1 * v1 + ...`; the first variable is
always 1. An alternative is a list of forms that are all at least 0. A clause is a list of
alternatives of which at least one holds. The certificate is a stream of numbers; nothing about it
is assumed. `check_sound`: if `check` accepts, the clauses contradict each other.
-/
namespace Jam

abbrev Form := List Int
abbrev Clause := List (List Form)

/-- The value of a form. -/
def ev (env : List Int) : Form → Int
  | [] => 0
  | c :: cs => match env with
    | [] => 0
    | v :: vs => c * v + ev vs cs

def fadd : Form → Form → Form
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: fadd f g

def fmul (k : Int) (f : Form) : Form := f.map (k * ·)

theorem ev_nil (env : List Int) : ev env [] = 0 := by cases env <;> rfl

theorem ev_fadd (env : List Int) (f g : Form) : ev env (fadd f g) = ev env f + ev env g := by
  induction f generalizing env g with
  | nil => simp [fadd, ev_nil]
  | cons a f ih =>
    cases g with
    | nil => simp [fadd, ev_nil]
    | cons b g =>
      cases env with
      | nil => simp [fadd, ev]
      | cons v vs => simp only [fadd, ev, ih, Int.add_mul]; omega

theorem ev_fmul (env : List Int) (k : Int) (f : Form) : ev env (fmul k f) = k * ev env f := by
  induction f generalizing env with
  | nil => simp [fmul, ev_nil]
  | cons a f ih =>
    cases env with
    | nil => simp [fmul, ev]
    | cons v vs =>
      have := ih vs
      simp only [fmul] at this
      simp only [fmul, List.map_cons, ev, this, Int.mul_add, Int.mul_assoc]

def AllNonneg (env : List Int) (C : List Form) : Prop := ∀ f ∈ C, 0 ≤ ev env f
def Holds (env : List Int) (c : Clause) : Prop := ∃ alt ∈ c, AllNonneg env alt

/-- The stream: big numbers, each holding 64 digits in base 65536, lowest digit first. -/
abbrev Stream := Nat × Nat × List Nat

def next : Stream → Nat × Stream
  | (0, _, []) => (0, 0, 0, [])
  | (0, _, w :: ws) => (w % 65536, 63, w / 65536, ws)
  | (n + 1, w, ws) => (w % 65536, n, w / 65536, ws)

/-! Adding forms coefficient by coefficient is slow in the kernel. So a form is packed into one
whole number, with its coefficients as digits in base `2 ^ 40`. As long as all coefficients are
small, nothing is lost (`unpack`). -/

/-- The packed form. -/
def pack : Form → Int
  | [] => 0
  | c :: cs => c + 1099511627776 * pack cs

/-- All coefficients are between `-K` and `K`. -/
def Small (K : Int) (f : Form) : Prop := ∀ c ∈ f, -K ≤ c ∧ c ≤ K

theorem pack_fadd (f g : Form) : pack (fadd f g) = pack f + pack g := by
  induction f generalizing g with
  | nil => simp [fadd, pack]
  | cons a f ih =>
    cases g with
    | nil => simp [fadd, pack]
    | cons b g => simp only [fadd, pack, ih]; omega

theorem pack_fmul (k : Int) (f : Form) : pack (fmul k f) = k * pack f := by
  induction f with
  | nil => simp [fmul, pack]
  | cons a f ih =>
    simp only [fmul] at ih
    simp only [fmul, List.map_cons, pack, ih, Int.mul_add]
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm k 1099511627776]

theorem small_fadd {K M : Int} {f g : Form} (hK : 0 ≤ K) (hM : 0 ≤ M) (hf : Small K f)
    (hg : Small M g) : Small (K + M) (fadd f g) := by
  induction f generalizing g with
  | nil => intro c hc; have := hg c (by simpa [fadd] using hc); omega
  | cons a f ih =>
    cases g with
    | nil => intro c hc; have := hf c (by simpa [fadd] using hc); omega
    | cons b g =>
      intro c hc
      rcases List.mem_cons.1 (by simpa only [fadd] using hc) with rfl | hc
      · have h1 := hf a List.mem_cons_self
        have h2 := hg b List.mem_cons_self
        omega
      · exact ih (fun c h => hf c (List.mem_cons_of_mem _ h))
          (fun c h => hg c (List.mem_cons_of_mem _ h)) c hc

theorem small_fmul {M : Int} {f : Form} (k : Nat) (hf : Small M f) :
    Small (k * M) (fmul k f) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have h := hf d hd
  have hk : (0 : Int) ≤ k := Int.natCast_nonneg k
  refine ⟨?_, Int.mul_le_mul_of_nonneg_left h.2 hk⟩
  rw [← Int.mul_neg]
  exact Int.mul_le_mul_of_nonneg_left h.1 hk

/-- A form with small coefficients that packs to a small number is that number. -/
theorem unpack (env : List Int) (f : Form) (hf : Small 500000000000 f) (d : Int)
    (hd : -500000000000 ≤ d ∧ d ≤ 500000000000) (h : pack f = d) :
    (d = 0 → ev env f = 0) ∧ ev (1 :: env) f = d := by
  induction f generalizing env d with
  | nil => simp only [pack] at h; subst h; exact ⟨fun _ => ev_nil _, ev_nil _⟩
  | cons c cs ih =>
    have hc := hf c List.mem_cons_self
    simp only [pack] at h
    have h0 : pack cs = 0 := by omega
    have hcd : c = d := by omega
    have ih := fun e => ih e (fun c h => hf c (List.mem_cons_of_mem _ h)) 0 (by omega) h0
    constructor
    · intro hd0
      cases env with
      | nil => rfl
      | cons v vs => simp only [ev, (ih vs).1 rfl, hcd, hd0]; simp
    · simp only [ev, (ih env).1 rfl, hcd]; omega

/-- Member `i` of a list of packed forms, or 0. -/
def nth : List Int → Nat → Int
  | [], _ => 0
  | f :: _, 0 => f
  | _ :: C, i + 1 => nth C i

/-- Add up `m` multiples of constraints, as told by the stream. `K` is the sum of the multipliers. -/
def combine (C : List Int) : Nat → Stream → Nat → Int → Nat × Int × Stream
  | 0, s, K, acc => (K, acc, s)
  | m + 1, s, K, acc =>
    match next s with
    | (k, s) => match next s with
      | (i, s) => combine C m s (Nat.add k K) (Int.add (Int.mul (Int.ofNat k) (nth C i)) acc)

/-- The packed number `x` comes from a form that is at least 0 and has coefficients up to `K`. -/
def Comes (env : List Int) (K : Int) (x : Int) : Prop :=
  ∃ f, pack f = x ∧ Small K f ∧ 0 ≤ ev env f

/-- Every packed constraint comes from a true one with coefficients up to 1000. -/
def AllCome (env : List Int) (C : List Int) : Prop := ∀ x ∈ C, Comes env 1000 x

theorem comes_nth {env : List Int} : ∀ {C : List Int}, AllCome env C → ∀ i,
    Comes env 1000 (nth C i)
  | [], _, _ => ⟨[], rfl, (by intro c hc; cases hc), (by rw [ev_nil]; exact Int.le_refl 0)⟩
  | _ :: _, h, 0 => h _ List.mem_cons_self
  | _ :: _, h, i + 1 => comes_nth (fun f hf => h f (List.mem_cons_of_mem _ hf)) i

theorem combine_succ (C : List Int) (m : Nat) (s : Stream) (K : Nat) (acc : Int) :
    combine C (m + 1) s K acc = combine C m (next (next s).2).2 (Nat.add (next s).1 K)
      (Int.add (Int.mul (Int.ofNat (next s).1) (nth C (next (next s).2).1)) acc) := rfl

theorem combine_comes {env : List Int} {C : List Int} (hC : AllCome env C) :
    ∀ m s (K : Nat) acc, Comes env (K * 1000) acc →
      Comes env ((combine C m s K acc).1 * 1000) (combine C m s K acc).2.1
  | 0, _, _, _, h => h
  | m + 1, s, K, acc, ⟨g, hg1, hg2, hg3⟩ => by
    rw [combine_succ]
    refine combine_comes hC m _ _ _ ?_
    generalize (next s).1 = k
    obtain ⟨f, hf1, hf2, hf3⟩ := comes_nth hC (next (next s).2).1
    refine ⟨fadd (fmul k f) g, ?_, ?_, ?_⟩
    · rw [pack_fadd, pack_fmul, hf1, hg1]; rfl
    · have := small_fadd (by omega) (by omega) (small_fmul k hf2) hg2
      have e : ((Nat.add k K : Nat) : Int) * 1000 = k * 1000 + K * 1000 := by
        show ((k + K : Nat) : Int) * 1000 = _
        omega
      rw [e]; exact this
    · rw [ev_fadd, ev_fmul]
      exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hf3) hg3

/-- The sum is a negative constant, and no digit can have overflowed. -/
def leaf (K : Nat) : Int → Bool
  | Int.negSucc n => Nat.blt n 400000000000 && Nat.blt K 500000000
  | _ => false

theorem leaf_sound {vs : List Int} {K : Nat} {x : Int} (h : leaf K x = true)
    (hx : Comes (1 :: vs) (K * 1000) x) : False := by
  obtain ⟨f, hf1, hf2, hf3⟩ := hx
  unfold leaf at h
  split at h
  · next n =>
    rw [Bool.and_eq_true] at h
    have h1 : n < 400000000000 := Nat.le_of_ble_eq_true h.1
    have h2 : K < 500000000 := Nat.le_of_ble_eq_true h.2
    have := (unpack vs f (fun c hc => by have := hf2 c hc; omega) _ (by omega) hf1).2
    omega
  · cases h

/-- Run `f` on every alternative, one after the other. -/
def each (f : Stream → List Int → Option Stream) (C : List Int) : List (List Int) → Stream →
    Option Stream
  | [], s => some s
  | alt :: r, s => match f s (alt ++ C) with
    | none => none
    | some s => each f C r s

/-- Digit 0: a leaf. Any other digit: split on a clause. -/
def run (cl : List (List (List Int))) : Nat → Stream → List Int → Option Stream
  | 0, _, _ => none
  | n + 1, s, C =>
    match next s with
    | (0, s) => match next s with
      | (m, s) => match combine C m s 0 0 with
        | (K, x, s) => match leaf K x with
          | true => some s
          | false => none
    | (_, s) => match next s with
      | (i, s) => match cl[i]? with
        | none => none
        | some c => each (run cl n) C c s

/-- One of the packed alternatives comes from true constraints. -/
def PHolds (env : List Int) (c : List (List Int)) : Prop := ∃ alt ∈ c, AllCome env alt

theorem each_sound {env : List Int} {f : Stream → List Int → Option Stream} {C : List Int}
    (hf : ∀ s D t, f s D = some t → ¬ AllCome env D) (hC : AllCome env C) :
    ∀ c s t, each f C c s = some t → ¬ PHolds env c
  | [], _, _, _ => by rintro ⟨_, h, _⟩; cases h
  | alt :: r, s, t, h => by
    unfold each at h
    split at h
    · cases h
    · next s' h' =>
      rintro ⟨x, hx, hn⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · refine hf _ _ _ h' ?_
        intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hn g hg
        · exact hC g hg
      · exact each_sound hf hC r _ _ h ⟨x, hx, hn⟩

theorem run_sound {vs : List Int} {cl : List (List (List Int))}
    (hcl : ∀ c ∈ cl, PHolds (1 :: vs) c) :
    ∀ n s C t, run cl n s C = some t → ¬ AllCome (1 :: vs) C
  | 0, _, _, _, h => by cases h
  | n + 1, s, C, t, h => by
    intro hC
    have ih := run_sound hcl n
    unfold run at h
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

def packClause (c : Clause) : List (List Int) := c.map fun alt => alt.map pack

/-- All coefficients are at most 1000 in absolute value. -/
def smallClause (c : Clause) : Bool :=
  c.all fun alt => alt.all fun f => f.all fun d => decide (-1000 ≤ d) && decide (d ≤ 1000)

theorem holds_pack {env : List Int} {c : Clause} (hs : smallClause c = true) (h : Holds env c) :
    PHolds env (packClause c) := by
  obtain ⟨alt, ha, hn⟩ := h
  refine ⟨_, List.mem_map.2 ⟨alt, ha, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  refine ⟨f, rfl, ?_, hn f hf⟩
  intro d hd
  simp only [smallClause, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs alt ha f hf d hd

/-- A certificate that the clauses contradict each other: the packed clauses, written out, and a
stream of numbers that the program `run` accepts. -/
def Refuted (cl : List Clause) : Prop :=
  ∃ (pcl : List (List (List Int))) (cert : List Nat), cl.all smallClause = true ∧
    cl.map packClause = pcl ∧ (run pcl 100 (0, 0, cert) []).isSome = true

theorem Refuted.sound {cl : List Clause} (h : Refuted cl) (vs : List Int)
    (hcl : ∀ c ∈ cl, Holds (1 :: vs) c) : False := by
  obtain ⟨_, cert, hs, rfl, h⟩ := h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  refine run_sound (vs := vs) ?_ _ _ _ _ ht (by intro f hf; cases hf)
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  exact holds_pack (List.all_eq_true.1 hs c hc) (hcl c hc)

end Jam
