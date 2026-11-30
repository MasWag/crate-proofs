import Proofs.ArrayBridge
import Proofs.UnicodeIdentSpec

namespace UnicodeIdentCertificate

private def startTrieList : List Nat :=
  (unicode_ident.tables.TRIE_START.val.flatMap fun row => row.val.map (·.val)).take 511

private def continueTrieList : List Nat :=
  (unicode_ident.tables.TRIE_CONTINUE.val.flatMap fun row => row.val.map (·.val)).take 1793

private def leafList : List Nat :=
  (unicode_ident.tables.LEAF.val.flatMap fun row => row.val.map (·.val)).take 8064

private theorem startTrie_toList : UnicodeIdentModel.startTrie.toList = startTrieList :=
  UnicodeIdentModel.bytes_toList _ _

private theorem continueTrie_toList : UnicodeIdentModel.continueTrie.toList = continueTrieList :=
  UnicodeIdentModel.bytes_toList _ _

private theorem leaf_toList : UnicodeIdentModel.leaf.toList = leafList :=
  UnicodeIdentModel.bytes_toList _ _

open UnicodeIdentSpec (Ranges)

private def checkRange (p : Nat → Bool) (base : Nat) : Nat → Bool
  | 0 => p base
  | count + 1 => p (base + count + 1) && checkRange p base count

private theorem checkRange_sound (p : Nat → Bool) (base count n : Nat)
    (h : checkRange p base count = true) (lo : base ≤ n) (hi : n ≤ base + count) :
    p n = true := by
  induction count with
  | zero =>
      have he : n = base := by omega
      simpa [checkRange, he] using h
  | succ count ih =>
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases last : n = base + count + 1
      · simpa [last] using h.1
      · exact ih h.2 (by omega)

/-- Recognize intervals on which one branch and one interval determine the same result. -/
private def uniform (first last : Nat) : Ranges → Option Bool
  | .interval lo hi =>
      if lo ≤ first ∧ last ≤ hi then some true
      else if last < lo ∨ hi < first then some false
      else none
  | .split cut l r =>
      if last < cut then uniform first last l
      else if cut ≤ first then uniform first last r else none

private theorem uniform_sound (t : Ranges) (first last n : Nat) (b : Bool)
    (h : uniform first last t = some b) (lo : first ≤ n) (hi : n ≤ last) :
    t.contains n = b := by
  induction t with
  | interval a z =>
      simp only [uniform] at h
      split at h
      · rename_i incl
        cases Option.some.inj h
        simp [Ranges.contains, show a ≤ n by omega, show n ≤ z by omega]
      · split at h
        · rename_i disj
          cases Option.some.inj h
          have : ¬ (a ≤ n ∧ n ≤ z) := by omega
          simp [Ranges.contains, this]
        · contradiction
  | split cut l r il ir =>
      simp only [uniform] at h
      split at h
      · rename_i hcut
        simp [Ranges.contains, show n < cut by omega, il h]
      · split at h
        · rename_i hcut
          simp [Ranges.contains, show ¬n < cut by omega, ir h]
        · contradiction

private def checkBytes (p : Nat → Nat → Bool) : Nat → List Nat → Nat → Bool
  | _, _, 0 => true
  | i, b :: bs, count + 1 => p i b && checkBytes p (i + 1) bs count
  | _, [], _ + 1 => false

private theorem checkBytes_sound (p : Nat → Nat → Bool) (i : Nat) (bs : List Nat)
    (count k : Nat) (h : checkBytes p i bs count = true) (hk : k < count) :
    p (i + k) (bs[k]!) = true := by
  induction count generalizing i bs k with
  | zero => omega
  | succ count ih =>
    cases bs with
    | nil => simp [checkBytes] at h
    | cons b bs =>
      simp only [checkBytes, Bool.and_eq_true] at h
      cases k with
      | zero => simpa using h.1
      | succ k =>
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (i + 1) bs k h.2 (by omega)

private theorem getElem!_drop (xs : List Nat) (offset i : Nat) :
    (xs.drop offset)[i]! = xs[offset + i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop]

private theorem testBit_fill (b : Bool) (i : Nat) (hi : i < 8) :
    (if b then 255 else 0 : Nat).testBit i = b := by
  have h : checkRange (fun j => (255 : Nat).testBit j) 0 7 = true := by decide
  cases b with
  | false => simp
  | true => exact checkRange_sound _ _ _ _ h (Nat.zero_le _) (by omega)

/-- A byte can be discharged with one range query when all eight results agree. -/
private def checkByte (t : Ranges) (first byte : Nat) : Bool :=
  match uniform first (first + 7) t with
  | some b => byte == if b then 255 else 0
  | none => checkRange (fun bit => byte.testBit bit == t.contains (first + bit)) 0 7

private theorem checkByte_sound (t : Ranges) (first byte bit : Nat)
    (h : checkByte t first byte = true) (hb : bit < 8) :
    byte.testBit bit = t.contains (first + bit) := by
  unfold checkByte at h
  split at h
  · rename_i b hu
    rw [beq_iff_eq] at h
    rw [h, testBit_fill b bit hb, uniform_sound t _ _ _ b hu (by omega) (by omega)]
  · simpa using checkRange_sound _ _ _ bit h (Nat.zero_le _) (by omega)

private def checkBlock (t : Ranges) (leaf : List Nat) (offset block : Nat) : Bool :=
  let first := block * 512
  let bytes := leaf.drop offset
  match uniform first (first + 511) t with
  | some b => checkBytes (fun _ byte => byte == if b then 255 else 0) 0 bytes 64
  | none =>
      checkBytes (fun i byte =>
        if block = 0 ∧ i < 16 then true else
        checkByte t (first + i * 8) byte)
        0 bytes 64

private theorem checkBlock_sound (t : Ranges) (leaf : List Nat) (offset block n : Nat)
    (h : checkBlock t leaf offset block = true) (hn : n / 512 = block) (ha : 128 ≤ n) :
    leaf[offset + n / 8 % 64]!.testBit (n % 8) = t.contains n := by
  have hbit : n % 8 ≤ 7 := by omega
  have hstart : block * 512 ≤ n := by omega
  have hend : n ≤ block * 512 + 511 := by omega
  simp only [checkBlock] at h
  split at h
  · rename_i b hb
    have hval := checkBytes_sound _ _ _ _ (n / 8 % 64) h (by omega)
    simp only [getElem!_drop] at hval
    rw [beq_iff_eq] at hval
    rw [hval, testBit_fill b _ (by omega), uniform_sound t _ _ _ b hb hstart hend]
  · have hval := checkBytes_sound _ _ _ _ (n / 8 % 64) h (by omega)
    simp only [Nat.zero_add, getElem!_drop] at hval
    have hascii : ¬ (block = 0 ∧ n / 8 % 64 < 16) := by omega
    simp only [hascii, ite_false] at hval
    have hspec := checkByte_sound t _ _ (n % 8) hval (by omega)
    have hpos : block * 512 + (n / 8 % 64) * 8 + n % 8 = n := by omega
    rwa [hpos] at hspec

private def checkAscii (t : Ranges) (mask : Nat) : Bool :=
  checkRange (fun n => mask.testBit n == t.contains n) 0 127

private def checkPage (t : Ranges) (trie leaf : List Nat) (base first count : Nat) : Bool :=
  checkBytes (fun block chunk => checkBlock t leaf (base + chunk * 32) block)
    first (trie.drop first) count

private theorem checkPage_sound (t : Ranges) (trie leaf : List Nat) (base first count block : Nat)
    (h : checkPage t trie leaf base first count = true)
    (hfirst : first ≤ block) (hlast : block < first + count) :
    checkBlock t leaf (base + trie[block]! * 32) block = true := by
  have hblock := checkBytes_sound _ _ _ _ (block - first) h (by omega)
  simpa only [getElem!_drop, show first + (block - first) = block by omega] using hblock

private def checkZeroBlock (trie leaf : List Nat) (base : Nat) : Bool :=
  let offset := base + trie[17]! * 32
  checkBytes (fun _ byte => byte == 0) 0 (leaf.drop offset) 64

private theorem lookup_eq_contains (t : Ranges) (mask : Nat) (trie : Array Nat) (base : Nat)
    (trieList leafList : List Nat)
    (trieEq : trie.toList = trieList) (leafEq : UnicodeIdentModel.leaf.toList = leafList)
    (ascii : checkAscii t mask = true)
    (prefixOk : ∀ block, block < trieList.length →
      checkBlock t leafList (base + trieList[block]! * 32) block = true)
    (tail : uniform (trieList.length * 512) 1114111 t = some false)
    (zeroBlock : checkZeroBlock trieList leafList base = true)
    (n : Nat) (hn : n < 1114112) : UnicodeIdentModel.lookup mask trie base n = t.contains n := by
  have hlen : trieList.length = trie.size := by simp [← trieEq]
  by_cases ha : n < 128
  · have h := checkRange_sound _ _ _ n ascii (Nat.zero_le _) (by omega)
    simpa [UnicodeIdentModel.lookup, ha] using h
  · by_cases htrie : n / 512 < trie.size
    · have h := prefixOk (n / 512) (by rwa [hlen])
      have hb := checkBlock_sound t leafList (base + trieList[n / 512]! * 32)
        (n / 512) n h rfl (by omega)
      simp only [← trieEq, ← leafEq, Array.getElem!_toList] at hb
      simpa only [UnicodeIdentModel.lookup, ha, htrie, ite_false, ite_true] using hb
    · have hspec := uniform_sound t _ _ n false tail (by omega) (by omega)
      have h := checkBytes_sound _ _ _ _ (n / 8 % 64) zeroBlock (by omega)
      simp only [getElem!_drop, beq_iff_eq, ← trieEq, ← leafEq, Array.getElem!_toList] at h
      simp [UnicodeIdentModel.lookup, ha, htrie, hspec, h]

-- Keep certificate decisions on small pages so each kernel check has a bounded working set.
section
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private abbrev startPageOk (first count : Nat) : Prop :=
  checkPage UnicodeIdentSpec.xidStartRanges startTrieList leafList 0 first count = true

private theorem startLength : startTrieList.length = 511 := by decide +kernel
private theorem startPage0 : startPageOk 0 128 := by decide +kernel
private theorem startPage1 : startPageOk 128 128 := by decide +kernel
private theorem startPage2 : startPageOk 256 128 := by decide +kernel
private theorem startPage3 : startPageOk 384 127 := by decide +kernel

private theorem startPrefix (block : Nat) (hb : block < startTrieList.length) :
    checkBlock UnicodeIdentSpec.xidStartRanges leafList
      (0 + startTrieList[block]! * 32) block = true := by
  rw [startLength] at hb
  by_cases h0 : block < 128
  · exact checkPage_sound _ _ _ _ _ _ _ startPage0 (by omega) (by omega)
  by_cases h1 : block < 256
  · exact checkPage_sound _ _ _ _ _ _ _ startPage1 (by omega) (by omega)
  by_cases h2 : block < 384
  · exact checkPage_sound _ _ _ _ _ _ _ startPage2 (by omega) (by omega)
  exact checkPage_sound _ _ _ _ _ _ _ startPage3 (by omega) (by omega)

/-- On the Unicode code point range, the numeric start lookup agrees with the UCD. -/
theorem xidStart_eq_spec (n : Nat) (hn : n < 1114112) :
    UnicodeIdentModel.xidStart n = UnicodeIdentSpec.xidStart n :=
  lookup_eq_contains _ _ _ _ _ _ startTrie_toList leaf_toList
    (by decide +kernel) startPrefix (by decide +kernel) (by decide +kernel) n hn

private abbrev continuePageOk (first count : Nat) : Prop :=
  checkPage UnicodeIdentSpec.xidContinueRanges continueTrieList leafList 3072 first count = true

private theorem continueLength : continueTrieList.length = 1793 := by decide +kernel
private theorem continuePage0 : continuePageOk 0 128 := by decide +kernel
private theorem continuePage1 : continuePageOk 128 128 := by decide +kernel
private theorem continuePage2 : continuePageOk 256 128 := by decide +kernel
private theorem continuePage3 : continuePageOk 384 128 := by decide +kernel
private theorem continuePage4 : continuePageOk 512 128 := by decide +kernel
private theorem continuePage5 : continuePageOk 640 128 := by decide +kernel
private theorem continuePage6 : continuePageOk 768 128 := by decide +kernel
private theorem continuePage7 : continuePageOk 896 128 := by decide +kernel
private theorem continuePage8 : continuePageOk 1024 128 := by decide +kernel
private theorem continuePage9 : continuePageOk 1152 128 := by decide +kernel
private theorem continuePage10 : continuePageOk 1280 128 := by decide +kernel
private theorem continuePage11 : continuePageOk 1408 128 := by decide +kernel
private theorem continuePage12 : continuePageOk 1536 128 := by decide +kernel
private theorem continuePage13 : continuePageOk 1664 128 := by decide +kernel
private theorem continuePage14 : continuePageOk 1792 1 := by decide +kernel

private theorem continuePrefix (block : Nat) (hb : block < continueTrieList.length) :
    checkBlock UnicodeIdentSpec.xidContinueRanges leafList
      (3072 + continueTrieList[block]! * 32) block = true := by
  rw [continueLength] at hb
  by_cases h0 : block < 128
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage0 (by omega) (by omega)
  by_cases h1 : block < 256
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage1 (by omega) (by omega)
  by_cases h2 : block < 384
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage2 (by omega) (by omega)
  by_cases h3 : block < 512
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage3 (by omega) (by omega)
  by_cases h4 : block < 640
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage4 (by omega) (by omega)
  by_cases h5 : block < 768
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage5 (by omega) (by omega)
  by_cases h6 : block < 896
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage6 (by omega) (by omega)
  by_cases h7 : block < 1024
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage7 (by omega) (by omega)
  by_cases h8 : block < 1152
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage8 (by omega) (by omega)
  by_cases h9 : block < 1280
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage9 (by omega) (by omega)
  by_cases h10 : block < 1408
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage10 (by omega) (by omega)
  by_cases h11 : block < 1536
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage11 (by omega) (by omega)
  by_cases h12 : block < 1664
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage12 (by omega) (by omega)
  by_cases h13 : block < 1792
  · exact checkPage_sound _ _ _ _ _ _ _ continuePage13 (by omega) (by omega)
  exact checkPage_sound _ _ _ _ _ _ _ continuePage14 (by omega) (by omega)

/-- On the Unicode code point range, the numeric continue lookup agrees with the UCD. -/
theorem xidContinue_eq_spec (n : Nat) (hn : n < 1114112) :
    UnicodeIdentModel.xidContinue n = UnicodeIdentSpec.xidContinue n :=
  lookup_eq_contains _ _ _ _ _ _ continueTrie_toList leaf_toList
    (by decide +kernel) continuePrefix (by decide +kernel) (by decide +kernel) n hn

end

end UnicodeIdentCertificate
