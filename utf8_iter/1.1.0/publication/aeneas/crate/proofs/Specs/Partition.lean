import Specs.Utf8

namespace Utf8Iter.Spec

theorem width_bounds {lead n : Nat} (h : width lead = some n) : 1 ≤ n ∧ n ≤ 4 := by
  unfold width at h
  repeat' split at h
  all_goals simp_all <;> omega

theorem continuations_prefix (lead : Nat) (bs : List UInt8) :
    continuations lead bs <+: bs := by
  cases bs with
  | nil => simp [continuations]
  | cons b bs =>
    simp only [continuations]
    split
    · obtain ⟨tail, h⟩ := List.takeWhile_prefix (l := bs) (fun x => between x.toNat 0x80 0xbf)
      exact ⟨tail, by simp [h]⟩
    · simp

theorem first_bounds (b : UInt8) (bs : List UInt8) :
    1 ≤ (first b bs).1 ∧ (first b bs).1 ≤ 4 ∧ (first b bs).1 ≤ 1 + bs.length := by
  unfold first
  split
  · simp
  · rename_i n h
    have hw := width_bounds h
    have hp := (continuations_prefix b.toNat (bs.take (n-1))).length_le
    simp only [List.length_take] at hp
    dsimp
    omega

theorem partitionFrom_cons (pos : Nat) (b : UInt8) (bs : List UInt8) :
    partitionFrom pos (b :: bs) =
      ⟨pos, (b :: bs).take (first b bs).1, (first b bs).2⟩ ::
        partitionFrom (pos + (first b bs).1) ((b :: bs).drop (first b bs).1) := by
  rw [partitionFrom]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (first b bs).1 ≠ 0 by
    have h := first_bounds b bs; omega)
  generalize hv : first b bs = v at *
  rcases v with ⟨k, cp⟩
  simp_all

/-- A candidate suffix qualifies when one forward decoding step consumes all of it. -/
def singleShape (lead : UInt8) (rest : List UInt8) : Option (Nat × Option (List UInt8)) :=
  let (n, cp) := first lead rest
  if n = rest.length + 1 then
    some (n, cp.map (fun _ => lead :: rest))
  else none

/-- Inspect at most the four trailing bytes in descending order of suffix length. -/
def lastShapeRev : List UInt8 → Nat × Option (List UInt8)
  | [] => (0, none)
  | z :: zs =>
    let one := singleShape z []
    let two := zs.head?.bind (fun y => singleShape y [z])
    let three := (zs.drop 1).head?.bind (fun x => singleShape x (zs.take 1 ++ [z]))
    let four := (zs.drop 2).head?.bind (fun w => singleShape w ((zs.take 2).reverse ++ [z]))
    (four.or (three.or (two.or one))).getD (0, none)

def lastShape (bytes : List UInt8) := lastShapeRev bytes.reverse

private def continuation (b : UInt8) := between b.toNat 0x80 0xbf

private theorem allowedSecond_cont {lead byte : Nat} (h : allowedSecond lead byte = true) :
    between byte 0x80 0xbf = true := by
  unfold allowedSecond at h
  split at h <;> simp_all [between] <;> omega

private theorem conts_all (lead : Nat) (xs : List UInt8) :
    (continuations lead xs).all continuation = true := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    simp only [continuations]
    split
    · rename_i h
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨allowedSecond_cont h, List.all_takeWhile⟩
    · rfl

private theorem first_all (b : UInt8) (bs : List UInt8) :
    (bs.take ((first b bs).1 - 1)).all continuation = true := by
  unfold first
  split
  · rfl
  · rename_i n h
    let cs := continuations b.toNat (bs.take (n - 1))
    obtain ⟨tail, ht⟩ := (continuations_prefix b.toNat (bs.take (n-1))).trans (List.take_prefix _ _)
    change (bs.take (1 + cs.length - 1)).all _ = true
    rw [show 1 + cs.length - 1 = cs.length by omega]
    change cs ++ tail = bs at ht
    rw [← ht, List.take_left]
    exact conts_all _ _

private def scanShape : List UInt8 → Nat × Option (List UInt8)
  | [] => (0, none)
  | b :: bs => (singleShape b bs).getD (scanShape bs)

private theorem scanShape_skip (xs ys : List UInt8) (h : xs.all continuation = true)
    (hy : ys ≠ []) : scanShape (xs ++ ys) = scanShape ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hb := h.1
    simp [continuation, between] at hb
    have hw : width b.toNat = none := by
      unfold width between
      repeat' split
      all_goals simp_all <;> omega
    simpa [scanShape, singleShape, first, hw, hy] using ih h.2

private def tokenShape (t : Token) : Nat × Option (List UInt8) :=
  (t.bytes.length, t.scalar.map (fun _ => t.bytes))

private theorem scanShape_partition (pos : Nat) (input : List UInt8) :
    scanShape input = ((partitionFrom pos input).getLast?.map tokenShape).getD (0, none) := by
  match input with
  | [] => simp [scanShape, partitionFrom]
  | b :: bs =>
    let n := (first b bs).1
    let a := bs.take (n - 1)
    let rest := bs.drop (n - 1)
    have bounds := first_bounds b bs
    have hsplit : a ++ rest = bs := List.take_append_drop _ _
    have ha : a.length = n - 1 := by dsimp [a, n]; simp; omega
    have hvalid := first_all b bs
    change a.all continuation = true at hvalid
    by_cases hr : rest = []
    · have hbs : a = bs := by simpa [hr] using hsplit
      have hn : n = bs.length + 1 := by rw [hbs] at ha; dsimp [n] at *; omega
      have hn' : (first b bs).1 = bs.length + 1 := hn
      simp [scanShape, singleShape, hn', partitionFrom, tokenShape, List.take_of_length_le]
    · have hlen : n ≠ bs.length + 1 := by
        intro he
        apply hr
        simp [rest, he]
      change (first b bs).1 ≠ bs.length + 1 at hlen
      have hscan := scanShape_skip a rest hvalid hr
      rw [hsplit] at hscan
      have ih := scanShape_partition (pos + n) rest
      have hp : partitionFrom (pos+n) rest ≠ [] := by
        cases he : rest with
        | nil => contradiction
        | cons c cs => simp [partitionFrom_cons]
      rw [partitionFrom]
      change scanShape (b :: bs) =
        (((_ :: partitionFrom (pos+n) rest).getLast?).map tokenShape).getD (0, none)
      rw [List.getLast?_cons]
      cases hp' : (partitionFrom (pos+n) rest).getLast? with
      | none => simp_all
      | some t =>
        simp [scanShape, singleShape, hlen, hscan, ih, hp']
termination_by input.length
decreasing_by
  dsimp [rest, n]
  simp [List.length_drop]
  omega

private theorem scanShape_finalFour (xs ys : List UInt8) (hy : 4 ≤ ys.length) :
    scanShape (xs ++ ys) = scanShape ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have h := (first_bounds b (bs ++ ys)).2.1
    have hn : (first b (bs ++ ys)).1 ≠ (bs ++ ys).length + 1 := by
      simp only [List.length_append]; omega
    simp only [List.length_append] at hn
    simpa [scanShape, singleShape, hn] using ih

private theorem lastShapeRev_eq_scan (rev : List UInt8) :
    lastShapeRev rev = scanShape rev.reverse := by
  rcases rev with _ | ⟨z, _ | ⟨y, _ | ⟨x, _ | ⟨w, ws⟩⟩⟩⟩
  · rfl
  · simp [lastShapeRev, scanShape]
  · simp [lastShapeRev, scanShape]
  · simp [lastShapeRev, scanShape]
  · have hr : (z :: y :: x :: w :: ws).reverse = ws.reverse ++ [w,x,y,z] := by simp
    rw [hr, scanShape_finalFour _ _ (by simp)]
    simp [lastShapeRev, scanShape]

/-- The bounded reverse classifier returns exactly the width and valid bytes
of the final canonical token for every byte string and initial position. -/
theorem lastShape_partition (pos : Nat) (input : List UInt8) :
    lastShape input =
      ((partitionFrom pos input).getLast?.map (fun t =>
        (t.bytes.length, t.scalar.map (fun _ => t.bytes)))).getD (0, none) := by
  rw [lastShape, lastShapeRev_eq_scan, List.reverse_reverse]
  exact scanShape_partition pos input

private theorem continuations_take (lead : Nat) (xs : List UInt8) (i : Nat) :
    continuations lead (xs.take i) = (continuations lead xs).take i := by
  cases i <;> cases xs <;> simp [continuations]
  split <;> simp [List.take_takeWhile]

/-- Ending the input at any subsequent byte boundary preserves a completed
first step. This also applies to errors whose rejecting byte has been removed. -/
theorem first_take (b : UInt8) (bs : List UInt8) (i : Nat)
    (h : (first b bs).1 ≤ i + 1) : first b (bs.take i) = first b bs := by
  unfold first at *
  split at h
  · rfl
  · rename_i n hw
    dsimp at h ⊢
    have he : (bs.take i).take (n-1) = (bs.take (n-1)).take i := by
      rw [List.take_take, List.take_take, Nat.min_comm]
    rw [he, continuations_take, List.take_of_length_le (by omega)]

/-- Concatenating the original bytes of the partition recovers the input. -/
theorem partitionFrom_bytes (pos : Nat) (input : List UInt8) :
    (partitionFrom pos input).flatMap Token.bytes = input := by
  match input with
  | [] => simp [partitionFrom]
  | b :: bs =>
    rw [partitionFrom_cons, List.flatMap_cons, partitionFrom_bytes]
    exact List.take_append_drop _ _
termination_by input.length
decreasing_by
  have h := first_bounds b bs
  simp
  omega

/-- Re-decoding any prefix ending between canonical tokens preserves the
tokens, their original positions, and their error status. -/
theorem partitionFrom_prefix (pos : Nat) (input : List UInt8) (pre post : List Token)
    (h : partitionFrom pos input = pre ++ post) :
    partitionFrom pos (pre.flatMap Token.bytes) = pre := by
  induction pre generalizing pos input with
  | nil => simp [partitionFrom]
  | cons t ts ih =>
    cases input with
    | nil => simp [partitionFrom] at h
    | cons b bs =>
      rw [partitionFrom_cons] at h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      let n := (first b bs).1
      let rest := (b :: bs).drop n
      have hhead := first_bounds b bs
      have hn : 0 < n := by dsimp [n]; omega
      have hle : n ≤ (b :: bs).length := by simpa [n, Nat.add_comm] using hhead.2.2
      have hrest : rest = ts.flatMap Token.bytes ++ post.flatMap Token.bytes := by
        rw [← List.flatMap_append, ← h, partitionFrom_bytes]
      let cut := n + (ts.flatMap Token.bytes).length
      have hpre : (b :: bs).take n ++ ts.flatMap Token.bytes = (b :: bs).take cut := by
        have he : (b :: bs).take n ++ (ts.flatMap Token.bytes ++ post.flatMap Token.bytes) = b :: bs := by
          rw [← hrest, List.take_append_drop]
        calc
          _ = ((b :: bs).take n ++ (ts.flatMap Token.bytes ++ post.flatMap Token.bytes)).take cut := by
            rw [← List.append_assoc]
            have hlength : ((b :: bs).take n ++ ts.flatMap Token.bytes).length = cut := by
              simp only [cut, List.length_append, List.length_take, Nat.min_eq_left hle]
            rw [← hlength, List.take_left]
          _ = _ := congrArg (List.take cut) he
      have hcut : 0 < cut := by dsimp [cut]; omega
      have hfc := first_take b bs (cut-1) (by change n ≤ _; dsimp [cut]; omega)
      have heq : (b :: bs).take cut = b :: bs.take (cut - 1) := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcut)
        rw [hk]; simp
      simp only [List.flatMap_cons]
      rw [hpre, heq, partitionFrom_cons, hfc, ← heq]
      have htail : ((b :: bs).drop n).take (cut - n) = ts.flatMap Token.bytes := by
        change rest.take (cut-n) = _
        simp [hrest, cut]
      rw [List.take_take, Nat.min_eq_left (by change n ≤ cut; dsimp [cut]; omega),
          List.drop_take, htail, ih (pos+n) rest h]

/-- Removing the bytes selected by a back step preserves the entire
remaining canonical partition, including its absolute indices. -/
theorem partitionFrom_back (pos : Nat) (input : List UInt8) :
    partitionFrom pos (input.take (input.length - (lastShape input).1)) =
      (partitionFrom pos input).dropLast := by
  cases hl : (partitionFrom pos input).getLast? with
  | none =>
    have he : partitionFrom pos input = [] := by simpa using hl
    have hb := partitionFrom_bytes pos input
    rw [he] at hb
    change [] = input at hb
    simp [← hb, partitionFrom]
  | some t =>
    obtain ⟨ts, ht⟩ := List.getLast?_eq_some_iff.mp hl
    have hs := lastShape_partition pos input
    simp [hl] at hs
    have hbytes := partitionFrom_bytes pos input
    rw [ht] at hbytes
    simp only [List.flatMap_append, List.flatMap_singleton] at hbytes
    have he : input.take (input.length - (lastShape input).1) = ts.flatMap Token.bytes := by
      rw [hs, ← hbytes]
      simp
    rw [he, ht, List.dropLast_concat]
    exact partitionFrom_prefix pos input ts [t] ht

/-- Each pending token occupies between one and four bytes. -/
theorem partitionFrom_size_hint (pos : Nat) (input : List UInt8) :
    (input.length + 3) / 4 ≤ (partitionFrom pos input).length ∧
      (partitionFrom pos input).length ≤ input.length := by
  match input with
  | [] => simp [partitionFrom]
  | b :: bs =>
    have h := first_bounds b bs
    let n := (first b bs).1
    have ih := partitionFrom_size_hint (pos+n) ((b :: bs).drop n)
    rw [partitionFrom_cons]
    simp only [List.length_cons, List.length_drop, n] at ih ⊢
    omega
termination_by input.length
decreasing_by
  simp
  omega

end Utf8Iter.Spec
