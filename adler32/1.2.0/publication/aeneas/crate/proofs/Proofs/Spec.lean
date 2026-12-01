import Std

namespace Adler32Spec

abbrev State := Nat × Nat
def base : Nat := 65521
def word : Nat := 2^32
def initial : State := (1, 0)
def unpack (v : Nat) : State := (v % 65536, v / 65536)
def pack (s : State) : Nat := s.1 + 65536 * s.2
def normalize (s : State) : State := (s.1 % base, s.2 % base)

def step (s : State) (x : Nat) : State :=
  let a := (s.1 + x) % base
  (a, (s.2 + a) % base)

def buffer (s : State) (xs : List Nat) : State :=
  xs.foldl step (normalize s)

/-- Modulo 2^32 before reducing modulo the Adler prime, including for large n. -/
def remove (s : State) (n x : Nat) : State :=
  ((s.1 + base - x) % base,
   ((s.2 + base - 1 + (word + base - n % word) * x) % word) % base)

/-- Intended rolling property for a specific head and remaining suffix. -/
def RollingLaw (x : Nat) (xs : List Nat) : Prop :=
  remove (buffer initial (x :: xs)) (xs.length + 1) x = buffer initial xs

theorem fold_zeros (a b n : Nat) (ha : a < base) (hb : b < base) :
    (List.replicate n 0).foldl step (a, b) = (a, (b + n*a) % base) := by
  induction n generalizing b with
  | zero => simp [Nat.mod_eq_of_lt hb]
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [step, Nat.add_zero, Nat.mod_eq_of_lt ha]
    rw [ih _ (Nat.mod_lt _ (by decide))]
    rw [Nat.mod_add_mod, Nat.succ_mul]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem rolling_counterexample : ¬ RollingLaw 255 (List.replicate 66032 0) := by
  unfold RollingLaw buffer
  rw [List.length_replicate, List.foldl_cons]
  change remove ((List.replicate 66032 0).foldl step (256, 256)) 66033 255 ≠
    (List.replicate 66032 0).foldl step (1, 0)
  rw [fold_zeros _ _ _ (by decide) (by decide), fold_zeros _ _ _ (by decide) (by decide)]
  decide

def rawStep (s : State) (x : Nat) : State :=
  (s.1 + x, s.2 + (s.1 + x))

def rawBuffer (s : State) (xs : List Nat) : State :=
  xs.foldl rawStep s

theorem normalize_rawStep (s : State) (x : Nat) :
    normalize (rawStep s x) = step (normalize s) x := by
  simp [normalize, rawStep, step, Nat.mod_add_mod, Nat.add_mod_mod]

theorem normalize_rawBuffer (s : State) (xs : List Nat) :
    normalize (rawBuffer s xs) = buffer s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change normalize (rawBuffer (rawStep s x) xs) = xs.foldl step (step (normalize s) x)
    rw [ih]
    simp [buffer, normalize_rawStep]

theorem buffer_append (s : State) (xs ys : List Nat) :
    buffer s (xs ++ ys) = buffer (buffer s xs) ys := by
  change (xs ++ ys).foldl step (normalize s) = ys.foldl step (normalize (buffer s xs))
  rw [List.foldl_append]
  change ys.foldl step (buffer s xs) = ys.foldl step (normalize (buffer s xs))
  rw [← normalize_rawBuffer]
  simp [normalize]

theorem rawBuffer_bounds (s : State) (xs : List Nat) (hx : ∀ x ∈ xs, x ≤ 255) :
    (rawBuffer s xs).1 ≤ s.1 + 255 * xs.length ∧
    2 * (rawBuffer s xs).2 ≤
      2*s.2 + 2*xs.length*s.1 + 255*xs.length*(xs.length+1) := by
  induction xs generalizing s with
  | nil => simp [rawBuffer]
  | cons x xs ih =>
    obtain ⟨ha, hb⟩ := ih (rawStep s x) (by grind)
    have hbyte := hx x (by simp)
    have hproduct := Nat.mul_le_mul_left (2*xs.length) hbyte
    change (rawBuffer (rawStep s x) xs).1 ≤ _ ∧ 2*(rawBuffer (rawStep s x) xs).2 ≤ _
    simp only [rawStep] at ha hb
    simp only [List.length_cons]
    simp only [rawStep]
    clear ih hx
    constructor <;> grind only

theorem rawBuffer_fits (s : State) (xs : List Nat) (ha : s.1 ≤ 65535) (hb : s.2 ≤ 65535)
    (hlen : xs.length ≤ 5552) (hx : ∀ x ∈ xs, x ≤ 255) :
    (rawBuffer s xs).1 < word ∧ (rawBuffer s xs).2 < word := by
  obtain ⟨h₁, h₂⟩ := rawBuffer_bounds s xs hx
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlen) ha
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left 255 hlen) (Nat.succ_le_succ hlen)
  simp only [Nat.succ_eq_add_one] at h₄
  unfold word
  omega

private theorem raw_offset (s : State) (xs : List Nat) (x y : Nat) :
    rawBuffer (s.1 + x, s.2 + y) xs =
    ((rawBuffer s xs).1 + x, (rawBuffer s xs).2 + y + xs.length * x) := by
  induction xs generalizing s y with
  | nil => simp [rawBuffer]
  | cons c cs ih =>
    change rawBuffer (rawStep (s.1 + x, s.2 + y) c) cs =
      ((rawBuffer (rawStep s c) cs).1 + x, (rawBuffer (rawStep s c) cs).2 + y + (cs.length + 1)*x)
    have h : rawStep (s.1 + x, s.2 + y) c = ((rawStep s c).1+x, (rawStep s c).2+(y+x)) := by
      simp [rawStep, Nat.add_comm, Nat.add_left_comm]
    rw [h, ih, Nat.add_mul]
    simp [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

private theorem cancel_offset (a d k r : Nat) (h : d ≤ k*base + r) :
    ((a+d)%base + (k*base + r - d)) % base = (a+r)%base := by
  rw [Nat.mod_add_mod]
  have hsum : a + d + (k*base+r-d) = (a+r) + k*base := by omega
  simp [hsum]

theorem rolling_bounded (x : Nat) (xs : List Nat) (hx : x ≤ 255) (hlen : xs.length+1 ≤ base) :
    RollingLaw x xs := by
  unfold RollingLaw
  rw [← normalize_rawBuffer, ← normalize_rawBuffer]
  change remove (normalize (rawBuffer (1+x,0+(1+x)) xs)) (xs.length+1) x =
    normalize (rawBuffer initial xs)
  rw [show (1+x,0+(1+x)) = (initial.1+x,initial.2+(1+x)) from rfl, raw_offset]
  generalize rawBuffer initial xs = s
  simp only [remove, normalize, Prod.mk.injEq]
  have hxbase : x ≤ base := by unfold base; omega
  constructor
  · have h := cancel_offset s.1 x 1 0 (by simpa using hxbase)
    simp only [Nat.one_mul, Nat.add_zero] at h
    rw [Nat.add_sub_assoc hxbase]
    exact h
  · let n := xs.length+1
    have hn : n ≤ base := hlen
    have hnword : n < word := Nat.lt_of_le_of_lt hn (by decide)
    have hprod := Nat.mul_le_mul (show base-n ≤ base by omega) hx
    have hr : (s.2 + (1+x) + xs.length*x) % base < base := Nat.mod_lt _ (by decide)
    have hsmall : (s.2 + (1+x) + xs.length*x) % base + base - 1 + (base-n)*x < word := by
      unfold word base at *; omega
    have hsub : word + base - n = word + (base - n) := by omega
    change (((s.2+(1+x)+xs.length*x)%base + base - 1 +
      (word + base - n%word)*x)%word)%base = s.2%base
    rw [Nat.mod_eq_of_lt hnword, hsub, Nat.add_mul]
    rw [show ∀ a b c : Nat, a+(b+c)=a+c+b from by intros; omega, Nat.mul_comm word x,
       Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsmall]
    have h1 : 1+x+xs.length*x = 1+n*x := by simp [n, Nat.add_mul]; omega
    have h2 : (base-n)*x + n*x = base*x := by rw [← Nat.add_mul, Nat.sub_add_cancel hn]
    have h3 : 1+n*x ≤ (1+x)*base := by rw [Nat.add_mul 1 x base, Nat.one_mul, Nat.mul_comm x base]; unfold base at *; omega
    have h4 := cancel_offset s.2 (1+n*x) (1+x) 0 (by simpa using h3)
    rw [Nat.add_assoc, h1]
    simp only [Nat.add_zero] at h4
    have h5 : (1+x)*base - (1+n*x) = base - 1 + (base-n)*x := by
      rw [Nat.add_mul 1 x base, Nat.one_mul, Nat.mul_comm x base]; unfold base at *; omega
    rw [h5] at h4
    rw [Nat.add_sub_assoc (show 1 ≤ base by decide), Nat.add_assoc]
    exact h4

end Adler32Spec
