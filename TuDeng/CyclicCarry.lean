/-
Copyright 2026 Hong Haomiao (dumbjack) and Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import TuDeng.HalfPlane

@[expose] public section

namespace TuDeng

/-! ### Fixed-length LSB-first binary words and `ZMod (2^k - 1)` -/

def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: toBits k (n / 2)

def fromBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * fromBits bs

lemma toBits_length (k n : ℕ) : (toBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [toBits, ih]

lemma fromBits_lt (bs : List Bool) : fromBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [fromBits]
  | cons b bs ih =>
    simp only [fromBits, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma fromBits_toBits (k n : ℕ) : fromBits (toBits k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [toBits, fromBits, Nat.mod_one]
  | succ k ih =>
    simp only [toBits, fromBits, ih, pow_succ']
    have hmod : n % (2 * 2 ^ k) = n % 2 + 2 * (n / 2 % 2 ^ k) := by
      rw [Nat.mod_mul]
    rw [hmod]
    have hbit : (n % 2 == 1).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [hbit]

lemma fromBits_toBits_of_lt {k n : ℕ} (hn : n < 2 ^ k) : fromBits (toBits k n) = n := by
  rw [fromBits_toBits, Nat.mod_eq_of_lt hn]

lemma toBits_fromBits (bs : List Bool) : toBits bs.length (fromBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, fromBits, toBits]
    have h1 : ((b.toNat + 2 * fromBits bs) % 2 == 1) = b := by
      cases b <;> simp [Nat.add_mod]
    have h2 : (b.toNat + 2 * fromBits bs) / 2 = fromBits bs := by
      cases b
      · simp
      · simp; omega
    rw [h1, h2, ih]

lemma ones_toBits_eq_digits_sum {k n : ℕ} (hn : n < 2 ^ k) :
    ones (toBits k n) = (Nat.digits 2 n).sum := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [toBits, ones]
  | succ k ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have h0 := ih (by positivity)
      simp only [Nat.digits_zero, List.sum_nil] at h0 ⊢
      simp only [toBits, Nat.zero_mod, Nat.zero_div, ones_cons]
      simpa using h0
    · rw [toBits, ones_cons, Nat.digits_def' (by omega) (by omega), List.sum_cons]
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
      rw [ih hdiv]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

lemma fromBits_append (u v : List Bool) :
    fromBits (u ++ v) = fromBits u + 2 ^ u.length * fromBits v := by
  induction u with
  | nil => simp [fromBits]
  | cons b u ih =>
    simp only [List.cons_append, fromBits, List.length_cons, pow_succ', ih]
    ring

lemma fromBits_map_not (bs : List Bool) :
    fromBits (bs.map (!·)) + fromBits bs = 2 ^ bs.length - 1 := by
  induction bs with
  | nil => simp [fromBits]
  | cons b bs ih =>
    simp only [List.map_cons, fromBits, List.length_cons, pow_succ']
    have hpow : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by omega)
    cases b <;> simp <;> omega

lemma ones_map_not (bs : List Bool) : ones (bs.map (!·)) + ones bs = bs.length := by
  induction bs with
  | nil => simp [ones]
  | cons b bs ih =>
    simp only [List.map_cons, List.length_cons, ones_cons]
    cases b <;> simp <;> omega

lemma fromBits_replicate_false (k : ℕ) : fromBits (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, fromBits, ih]

lemma fromBits_replicate_true (k : ℕ) : fromBits (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, fromBits, Bool.toNat_true, ih, pow_succ']
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    omega

lemma eq_replicate_false_of_fromBits_eq_zero {bs : List Bool} (h : fromBits bs = 0) :
    bs = List.replicate bs.length false := by
  have h1 := toBits_fromBits bs
  rw [h] at h1
  rw [← h1]
  clear h h1
  generalize bs.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [toBits]
    simp only [List.length_cons, List.replicate_succ, Nat.zero_mod, Nat.zero_div]
    rw [← ih]
    rfl

lemma eq_replicate_true_of_fromBits_eq_max {bs : List Bool} (h : fromBits bs = 2 ^ bs.length - 1) :
    bs = List.replicate bs.length true := by
  have hnot := fromBits_map_not bs
  have h0 : fromBits (bs.map (!·)) = 0 := by omega
  have hrep := eq_replicate_false_of_fromBits_eq_zero h0
  rw [List.length_map] at hrep
  have hmap : bs = (bs.map (!·)).map (!·) := by
    rw [List.map_map]
    have hcomp : ((!·) ∘ (!·) : Bool → Bool) = id := funext Bool.not_not
    rw [hcomp, List.map_id]
  rw [hmap, hrep, List.map_replicate]
  simp

/-! ### Finite set of all `k`-bit words -/

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (words k).image (false :: ·) ∪ (words k).image (true :: ·)

lemma mem_words {k : ℕ} {bs : List Bool} : bs ∈ words k ↔ bs.length = k := by
  induction k generalizing bs with
  | zero => simp [words]
  | succ k ih =>
    simp only [words, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩) <;> simp
    · intro hlen
      cases bs with
      | nil => simp at hlen
      | cons b l =>
        cases b
        · left; exact ⟨l, by simpa using hlen, rfl⟩
        · right; exact ⟨l, by simpa using hlen, rfl⟩

lemma card_words (k : ℕ) : (words k).card = 2 ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih, pow_succ']
    · ring
    · rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      cases h

/-! ### Cyclic rotation by `* 2` in `ZMod (2^k - 1)` -/

def rotateWord : List Bool → List Bool
  | [] => []
  | b :: bs => bs ++ [b]

lemma rotateWord_length (bs : List Bool) : (rotateWord bs).length = bs.length := by
  cases bs <;> simp [rotateWord]

lemma ones_rotateWord (bs : List Bool) : ones (rotateWord bs) = ones bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [rotateWord, ones_append, ones_cons]
    cases b <;> simp [ones, add_comm]

lemma zmod_two_mul_fromBits_rotateWord {k : ℕ} (hk : 1 ≤ k) (bs : List Bool)
    (hlen : bs.length = k) :
    (2 : ZMod (2 ^ k - 1)) * (fromBits (rotateWord bs) : ZMod (2 ^ k - 1)) =
      (fromBits bs : ZMod (2 ^ k - 1)) := by
  cases bs with
  | nil => simp at hlen; omega
  | cons b rest =>
    simp only [List.length_cons] at hlen
    have hrest : rest.length = k - 1 := by omega
    have hval : 2 * fromBits (rotateWord (b :: rest)) =
        fromBits (b :: rest) + b.toNat * (2 ^ k - 1) := by
      simp only [rotateWord, fromBits_append, fromBits, mul_zero, add_zero, hrest]
      have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ']
      have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      cases b
      · simp
      · simp; omega
    have hcast : ((2 * fromBits (rotateWord (b :: rest)) : ℕ) : ZMod (2 ^ k - 1)) =
        ((fromBits (b :: rest) + b.toNat * (2 ^ k - 1) : ℕ) : ZMod (2 ^ k - 1)) :=
      congrArg (Nat.cast : ℕ → ZMod (2 ^ k - 1)) hval
    push_cast at hcast
    simp only [ZMod.natCast_self, mul_zero, add_zero] at hcast
    exact hcast

lemma exists_rotation_true_false {k : ℕ} (hk : 2 ≤ k) (bs : List Bool) (hlen : bs.length = k)
    (h0 : 0 < fromBits bs) (hmax : fromBits bs < 2 ^ k - 1) :
    ∃ r : ℕ, ∃ v : List Bool, (rotateWord^[r] bs) = true :: false :: v := by
  have hhas_true : true ∈ bs := by
    by_contra h
    have hall : bs = List.replicate bs.length false := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun b hb => ?_⟩
      cases b
      · rfl
      · exact (h hb).elim
    rw [hall, fromBits_replicate_false] at h0
    omega
  have hhas_false : false ∈ bs := by
    by_contra h
    have hall : bs = List.replicate bs.length true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun b hb => ?_⟩
      cases b
      · exact (h hb).elim
      · rfl
    rw [hall, fromBits_replicate_true, hlen] at hmax
    omega
  -- Find an index i < k with bs[i] = true and bs[(i + 1) % k] = false
  have hex : ∃ i < k, bs[i]? = some true ∧ bs[(i + 1) % k]? = some false := by
    by_contra hall
    push Not at hall
    -- Since true ∈ bs, some index i₀ has bs[i₀] = true
    obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ : ∃ i₀ < k, bs[i₀]? = some true := by
      obtain ⟨i₀, hi₀_lt, hi₀_get⟩ := List.mem_iff_getElem.mp hhas_true
      exact ⟨i₀, by omega, by rw [List.getElem?_eq_getElem hi₀_lt, hi₀_get]⟩
    -- By induction on step d, bs[(i₀ + d) % k]? = some true
    have hall_true : ∀ d : ℕ, bs[(i₀ + d) % k]? = some true := by
      intro d
      induction d with
      | zero => simpa [Nat.mod_eq_of_lt hi₀_lt] using hi₀_eq
      | succ d ih =>
        have hlt : (i₀ + d) % k < k := Nat.mod_lt _ (by omega)
        have hne := hall ((i₀ + d) % k) hlt ih
        have hidx : ((i₀ + d) % k + 1) % k = (i₀ + (d + 1)) % k := by
          rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hidx] at hne
        have hlt2 : (i₀ + (d + 1)) % k < bs.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
        rw [List.getElem?_eq_getElem hlt2] at hne ⊢
        cases hval : bs[(i₀ + (d + 1)) % k]'hlt2
        · rw [hval] at hne; exact (hne rfl).elim
        · rfl
    -- Contradicts false ∈ bs
    obtain ⟨j, hj_lt, hj_get⟩ := List.mem_iff_getElem.mp hhas_false
    have hj_lt_k : j < k := by omega
    have hstep := hall_true (k + j - i₀)
    have hmod : (i₀ + (k + j - i₀)) % k = j := by
      have : i₀ + (k + j - i₀) = k + j := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj_lt_k]
    rw [hmod, List.getElem?_eq_getElem hj_lt, hj_get] at hstep
    cases hstep
  obtain ⟨i, hi_lt, hi_true, hi_next⟩ := hex
  have hrot_eq : ∀ r : ℕ, r ≤ bs.length → rotateWord^[r] bs = bs.drop r ++ bs.take r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hdrop : bs.drop r = bs[r]'(by omega) :: bs.drop (r + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop, List.cons_append, rotateWord, List.append_assoc]
      congr 1
      have htake : bs.take (r + 1) = bs.take r ++ [bs[r]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake]
  refine ⟨i, (rotateWord^[i] bs).drop 2, ?_⟩
  have hrot_i := hrot_eq i (by omega)
  have hlen_i : (rotateWord^[i] bs).length = k := by
    rw [hrot_i, List.length_append, List.length_drop, List.length_take]; omega
  have h0_get : (rotateWord^[i] bs)[0]? = some true := by
    rw [hrot_i, List.getElem?_append_left (by simp; omega)]
    simpa [List.getElem?_drop] using hi_true
  have h1_get : (rotateWord^[i] bs)[1]? = some false := by
    rw [hrot_i]
    by_cases hlast : i + 1 < k
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop]
      rw [Nat.mod_eq_of_lt hlast] at hi_next
      exact hi_next
    · have hi_eq : i = k - 1 := by omega
      rw [List.getElem?_append_right (by simp; omega)]
      have hsub : 1 - (bs.drop i).length = 0 := by simp [List.length_drop]; omega
      rw [hsub, List.getElem?_take_of_lt (by omega)]
      have hmod0 : (i + 1) % k = 0 := by
        rw [show i + 1 = k by omega, Nat.mod_self]
      rw [hmod0] at hi_next
      exact hi_next
  cases hw : rotateWord^[i] bs with
  | nil => simp [hw] at hlen_i; omega
  | cons a rest =>
    cases rest with
    | nil => simp [hw] at hlen_i; omega
    | cons b v =>
      rw [hw] at h0_get h1_get
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0_get
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1_get
      subst h0_get h1_get
      simp

/-! ### Binary addition with carry, cyclic carry solutions, and active-position trace -/

def addCarry : Bool → List Bool → List Bool → List Bool × Bool
  | c, [], _ => ([], c)
  | c, _ :: _, [] => ([], c)
  | c, a :: as, t :: ts =>
    let s := a.toNat + t.toNat + c.toNat
    let b := (s % 2 == 1)
    let c' := (s / 2 == 1)
    let res := addCarry c' as ts
    (b :: res.1, res.2)

def trace : Bool → List Bool → List Bool → List Bool
  | _, [], _ => []
  | _, _ :: _, [] => []
  | c, a :: as, t :: ts =>
    if c = t then trace c as ts
    else (!a) :: trace a as ts

lemma addCarry_length (c : Bool) (A T : List Bool) (h : A.length = T.length) :
    (addCarry c A T).1.length = A.length := by
  induction A generalizing c T with
  | nil => cases T <;> simp [addCarry]
  | cons a as ih =>
    cases T with
    | nil => simp at h
    | cons t ts =>
      simp only [addCarry, List.length_cons]
      rw [ih _ ts (by simpa using h)]

lemma addCarry_arith (c : Bool) (A T : List Bool) (h : A.length = T.length) :
    fromBits A + fromBits T + c.toNat =
      fromBits (addCarry c A T).1 + 2 ^ A.length * (addCarry c A T).2.toNat := by
  induction A generalizing c T with
  | nil =>
    cases T with
    | nil => simp [addCarry, fromBits]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases T with
    | nil => simp at h
    | cons t ts =>
      simp only [addCarry, fromBits, List.length_cons, pow_succ']
      set s := a.toNat + t.toNat + c.toNat
      have hs : s ≤ 3 := by cases a <;> cases t <;> cases c <;> decide
      have hbit : (s % 2 == 1).toNat = s % 2 := by
        rcases Nat.mod_two_eq_zero_or_one s with hm | hm <;> simp [hm]
      have hcar : (s / 2 == 1).toNat = s / 2 := by
        have : s / 2 = 0 ∨ s / 2 = 1 := by omega
        rcases this with hd | hd <;> simp [hd]
      have hrec := ih (s / 2 == 1) ts (by simpa using h)
      rw [hbit]
      rw [hcar] at hrec
      have hdiv : s = s % 2 + 2 * (s / 2) := (Nat.mod_add_div s 2).symm
      have hs_def : s = a.toNat + t.toNat + c.toNat := rfl
      linarith

lemma addCarry_ones_trace (c : Bool) (A T : List Bool) (h : A.length = T.length) :
    ones (addCarry c A T).1 + zeros (trace c A T) = ones A + ones (trace c A T) := by
  induction A generalizing c T with
  | nil => cases T <;> simp [addCarry, trace, ones, zeros]
  | cons a as ih =>
    cases T with
    | nil => simp at h
    | cons t ts =>
      simp only [addCarry, trace]
      have hlen : as.length = ts.length := by simpa using h
      by_cases hct : c = t
      · subst hct
        have hstep : ((a.toNat + c.toNat + c.toNat) % 2 == 1) = a ∧
            ((a.toNat + c.toNat + c.toNat) / 2 == 1) = c := by
          cases a <;> cases c <;> decide
        simp only [↓reduceIte, hstep.1, hstep.2, ones_cons]
        have hrec := ih c ts hlen
        omega
      · have hstep : ((a.toNat + t.toNat + c.toNat) % 2 == 1) = !a ∧
            ((a.toNat + t.toNat + c.toNat) / 2 == 1) = a := by
          cases a <;> cases t <;> cases c <;> simp_all
        simp only [hct, ↓reduceIte, hstep.1, hstep.2, ones_cons, zeros_cons]
        have hrec := ih a ts hlen
        cases a <;> simp <;> omega

lemma addCarry_final_carry_of_trace (c : Bool) (A T : List Bool) (h : A.length = T.length) :
    (trace c A T = [] → (addCarry c A T).2 = c) ∧
    (∀ u b, trace c A T = u ++ [b] → (addCarry c A T).2 = !b) := by
  induction A generalizing c T with
  | nil =>
    cases T with
    | nil =>
      simp [addCarry, trace]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases T with
    | nil => simp at h
    | cons t ts =>
      have hlen : as.length = ts.length := by simpa using h
      simp only [addCarry, trace]
      by_cases hct : c = t
      · subst hct
        have hstep : ((a.toNat + c.toNat + c.toNat) / 2 == 1) = c := by
          cases a <;> cases c <;> decide
        simp only [↓reduceIte, hstep]
        exact ih c ts hlen
      · have hstep : ((a.toNat + t.toNat + c.toNat) / 2 == 1) = a := by
          cases a <;> cases t <;> cases c <;> simp_all
        simp only [hct, ↓reduceIte, hstep]
        constructor
        · intro hnil; cases hnil
        · intro u b heq
          cases u with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, hnil⟩ := heq
            simpa using (ih a ts hlen).1 hnil
          | cons u0 us =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact (ih a ts hlen).2 us b heq.2

/-! ### Exact fiber count of `trace` (Lemma 3.3 + Proposition 3.4) -/

/-- Greedy matching characterization of `trace`: for any `ξ : Bool`, `u : List Bool`, `ts : List Bool`,
the number of `A ∈ words ts.length` with `trace (!ξ) A ts = u` is `2 ^ (ts.length - u.length)`
if `(ξ :: u).dropLast <+ ts` and `¬ (ξ :: u) <+ ts`, and `0` otherwise. -/
lemma card_filter_trace_eq (ξ : Bool) (ts : List Bool) (u : List Bool) :
    ((words ts.length).filter (fun A => trace (!ξ) A ts = u)).card =
      if List.Sublist (ξ :: u).dropLast ts ∧ ¬ List.Sublist (ξ :: u) ts
      then 2 ^ (ts.length - u.length) else 0 := by
  induction ts generalizing ξ u with
  | nil =>
    have hw : words 0 = {[]} := rfl
    rw [List.length_nil, hw]
    cases u with
    | nil =>
      simp [Finset.filter_singleton, trace, List.sublist_nil]
    | cons u0 us =>
      simp [trace]
  | cons t ts ih =>
    have hsplit_words : words (t :: ts).length =
        (words ts.length).image (false :: ·) ∪ (words ts.length).image (true :: ·) := rfl
    have hdisj : Disjoint ((words ts.length).image (false :: ·))
        ((words ts.length).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      cases h
    rw [hsplit_words, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hcard_cons : ∀ b : Bool,
        (((words ts.length).image (b :: ·)).filter (fun A => trace (!ξ) A (t :: ts) = u)).card =
        ((words ts.length).filter (fun as => trace (!ξ) (b :: as) (t :: ts) = u)).card := by
      intro b
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
    rw [hcard_cons false, hcard_cons true]
    by_cases hξt : (!ξ) = t
    · -- Inactive position: `t = !ξ`, so `t ≠ ξ`! Both `false` and `true` recurse to `trace (!ξ) as ts = u`
      have hne : ξ ≠ t := by cases ξ <;> cases t <;> simp_all
      have htr : ∀ b as, trace (!ξ) (b :: as) (t :: ts) = trace (!ξ) as ts := by
        intro b as; simp only [trace, hξt, ↓reduceIte]
      simp_rw [htr, ih ξ u]
      have hsub1 : List.Sublist (ξ :: u).dropLast (t :: ts) ↔ List.Sublist (ξ :: u).dropLast ts := by
        cases u with
        | nil => simp
        | cons u0 us =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil u0 us)]
          constructor
          · intro h; cases h with | cons _ h' => exact h' | cons_cons _ _ => exact (hne rfl).elim
          · intro h; exact h.cons t
      have hsub2 : List.Sublist (ξ :: u) (t :: ts) ↔ List.Sublist (ξ :: u) ts := by
        constructor
        · intro h; cases h with | cons _ h' => exact h' | cons_cons _ _ => exact (hne rfl).elim
        · intro h; exact h.cons t
      simp only [hsub1, hsub2]
      split_ifs with hcond
      · have hlen_le : u.length ≤ ts.length := by
          have := hcond.1.length_le
          simpa using this
        have hsub_len : (t :: ts).length - u.length = (ts.length - u.length) + 1 := by
          simp; omega
        rw [hsub_len, pow_succ']; ring
      · simp
    · -- Active position: `t = ξ`!
      have hteq : t = ξ := by cases ξ <;> cases t <;> simp_all
      subst hteq
      have htr : ∀ b as, trace (!t) (b :: as) (t :: ts) = (!b) :: trace b as ts := by
        intro b as; simp only [trace, hξt, ↓reduceIte]
      simp_rw [htr]
      cases u with
      | nil =>
        have hsub : List.Sublist [t] (t :: ts) := List.Sublist.cons_cons t (List.nil_sublist ts)
        simp [hsub]
      | cons u0 us =>
        have hsub1 : List.Sublist (t :: u0 :: us).dropLast (t :: ts) ↔
            List.Sublist (u0 :: us).dropLast ts := by
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil u0 us), List.cons_sublist_cons]
        have hsub2 : List.Sublist (t :: u0 :: us) (t :: ts) ↔ List.Sublist (u0 :: us) ts :=
          List.cons_sublist_cons
        simp only [hsub1, hsub2]
        have hlen_eq : (t :: ts).length - (u0 :: us).length = ts.length - us.length := by simp
        rw [hlen_eq]
        cases u0
        · -- u0 = false: only b = true matches `!b = false`
          have hfalse : ((words ts.length).filter (fun as => true :: trace false as ts = false :: us)).card = 0 := by
            simp
          have htrue : ((words ts.length).filter (fun as => false :: trace true as ts = false :: us)).card =
              ((words ts.length).filter (fun as => trace (!false) as ts = us)).card := by
            congr 1; ext as; simp
          simp only [Bool.not_false, Bool.not_true]
          rw [hfalse, htrue, zero_add, ih false us]
        · -- u0 = true: only b = false matches `!b = true`
          have htrue : ((words ts.length).filter (fun as => false :: trace true as ts = true :: us)).card = 0 := by
            simp
          have hfalse : ((words ts.length).filter (fun as => true :: trace false as ts = true :: us)).card =
              ((words ts.length).filter (fun as => trace (!true) as ts = us)).card := by
            congr 1; ext as; simp
          simp only [Bool.not_false, Bool.not_true]
          rw [htrue, hfalse, add_zero, ih true us]

lemma card_cyclic_c0_false (v : List Bool) :
    (((words (v.length + 2)).filter (fun A =>
      (addCarry false A (true :: false :: v)).2 = false ∧
      ones (addCarry false A (true :: false :: v)).1 < ones A)).card : ℚ) /
      (2 : ℚ) ^ (v.length + 2) = phiNeg (B1 (false :: v)) := by
  let T := true :: false :: v
  let S := (words (v.length + 2)).filter (fun A =>
    (addCarry false A T).2 = false ∧ ones (addCarry false A T).1 < ones A)
  have hmaps : ∀ A ∈ S, trace false A T ∈ (bd1 (false :: v)).filter (fun u => ones u < zeros u) := by
    intro A hA
    simp only [S, Finset.mem_filter, mem_words] at hA
    obtain ⟨hAlen, hcar, hones⟩ := hA
    cases A with
    | nil => simp at hAlen
    | cons a0 as =>
      have haslen : as.length = (false :: v).length := by simp at hAlen ⊢; omega
      have htr_eq : trace false (a0 :: as) T = (!a0) :: trace a0 as (false :: v) := by
        simp [T, trace]
      have hwt := addCarry_ones_trace false (a0 :: as) T (by simp [T, hAlen])
      have hlt_tr : ones (trace false (a0 :: as) T) < zeros (trace false (a0 :: as) T) := by omega
      -- Since trace is nonempty, its last bit must be `true` (since final carry is `false = !true`)
      have hne : trace false (a0 :: as) T ≠ [] := by rw [htr_eq]; exact List.cons_ne_nil _ _
      have hlast : (trace false (a0 :: as) T).getLast hne = true := by
        have hsp := (List.dropLast_append_getLast hne).symm
        have hc := (addCarry_final_carry_of_trace false (a0 :: as) T (by simp [T, hAlen])).2
          _ _ hsp
        rw [hcar] at hc
        cases hl : (trace false (a0 :: as) T).getLast hne
        · rw [hl] at hc; cases hc
        · rfl
      -- Also `as` witnesses that `trace a0 as (false :: v)` has positive fiber count!
      have hpos : 0 < ((words (false :: v).length).filter
          (fun a' => trace (!(!a0)) a' (false :: v) = trace a0 as (false :: v))).card := by
        apply Finset.card_pos.mpr
        refine ⟨as, Finset.mem_filter.mpr ⟨mem_words.mpr haslen, by simp⟩⟩
      rw [card_filter_trace_eq] at hpos
      split_ifs at hpos with hcond
      · simp only [Finset.mem_filter]
        refine ⟨mem_bd1.mpr ⟨(trace false (a0 :: as) T).dropLast, ?_, ?_, ?_⟩, hlt_tr⟩
        · rw [htr_eq]; exact hcond.1
        · have h := List.dropLast_append_getLast hne
          rw [hlast] at h; exact h.symm
        · rw [htr_eq]; exact hcond.2
      · simp at hpos
  -- Group S by `u = trace false A T`
  have hS_card : S.card = ∑ u ∈ (bd1 (false :: v)).filter (fun u => ones u < zeros u),
      2 ^ ((v.length + 2) - u.length) := by
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter] at hu
    obtain ⟨hubd, hult⟩ := hu
    rcases mem_bd1.mp hubd with ⟨um, hum_sub, rfl, hunot⟩
    have hne : um ++ [true] ≠ [] := by simp
    cases hu_cons : um ++ [true] with
    | nil => exact (hne hu_cons).elim
    | cons ξ u1 =>
      -- A ∈ S with trace false A T = ξ :: u1 iff A = (!ξ) :: as with trace (!ξ) as (false :: v) = u1
      have hfilt_eq : (S.filter (fun A => trace false A T = ξ :: u1)) =
          ((words (false :: v).length).filter (fun as => trace (!ξ) as (false :: v) = u1)).image
            ((!ξ) :: ·) := by
        ext A
        simp only [S, Finset.mem_filter, Finset.mem_image, mem_words]
        constructor
        · rintro ⟨⟨hAlen, _, _⟩, htr⟩
          cases A with
          | nil => simp at hAlen
          | cons a0 as =>
            simp only [T, trace, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at htr
            have ha0 : a0 = !ξ := by cases a0 <;> cases ξ <;> simp_all
            subst ha0
            exact ⟨as, ⟨by simp at hAlen ⊢; omega, by simpa using htr.2⟩, rfl⟩
        · rintro ⟨as, ⟨haslen, htr1⟩, rfl⟩
          have hAlen : ((!ξ) :: as).length = v.length + 2 := by simp at haslen ⊢; omega
          have htr : trace false ((!ξ) :: as) T = ξ :: u1 := by
            simp [T, trace, htr1]
          have hcar : (addCarry false ((!ξ) :: as) T).2 = false := by
            have h := (addCarry_final_carry_of_trace false ((!ξ) :: as) T (by simp [T, hAlen])).2
              um true (htr.trans hu_cons.symm)
            simpa using h
          have hwt := addCarry_ones_trace false ((!ξ) :: as) T (by simp [T, hAlen])
          rw [htr, ← hu_cons] at hwt
          exact ⟨⟨hAlen, hcar, by omega⟩, htr⟩
      rw [hfilt_eq, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        card_filter_trace_eq]
      have hcond : List.Sublist (ξ :: u1).dropLast (false :: v) ∧
          ¬ List.Sublist (ξ :: u1) (false :: v) := by
        rw [← hu_cons]
        exact ⟨by simpa using hum_sub, hunot⟩
      simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte, List.length_cons]
      congr 1
      have hlen_u : u1.length = um.length := by
        have := congrArg List.length hu_cons
        simp at this; omega
      omega
  rw [hS_card, Nat.cast_sum, Finset.sum_div]
  rw [B1, phiNeg_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [ω, phiNeg_single]
  split_ifs with hlt
  · have hlen_le : u.length ≤ v.length + 2 := by
      rcases mem_bd1.mp hu with ⟨um, hum_sub, rfl, _⟩
      have := hum_sub.length_le
      simp at this ⊢; omega
    simp only [Int.cast_one, zeros_add_ones]
    have hpow : (2 : ℚ) ^ (v.length + 2) = (2 : ℚ) ^ (v.length + 2 - u.length) * (2 : ℚ) ^ u.length := by
      rw [← pow_add, Nat.sub_add_cancel hlen_le]
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp
  · simp

lemma card_cyclic_c0_true (v : List Bool) :
    (((words (v.length + 2)).filter (fun A =>
      (addCarry true A (true :: false :: v)).2 = true ∧
      ones (addCarry true A (true :: false :: v)).1 < ones A)).card : ℚ) /
      (2 : ℚ) ^ (v.length + 2) = phiNeg (B0 v) := by
  let T := true :: false :: v
  let S := (words (v.length + 2)).filter (fun A =>
    (addCarry true A T).2 = true ∧ ones (addCarry true A T).1 < ones A)
  have hmaps : ∀ A ∈ S, trace true A T ∈ (bd0 v).filter (fun u => ones u < zeros u) := by
    intro A hA
    simp only [S, Finset.mem_filter, mem_words] at hA
    obtain ⟨hAlen, hcar, hones⟩ := hA
    cases A with
    | nil => simp at hAlen
    | cons a0 rest =>
      cases rest with
      | nil => simp at hAlen
      | cons a1 as =>
        have haslen : as.length = v.length := by simp at hAlen ⊢; omega
        have htr_eq : trace true (a0 :: a1 :: as) T = (!a1) :: trace a1 as v := by
          simp [T, trace]
        have hwt := addCarry_ones_trace true (a0 :: a1 :: as) T (by simp [T, hAlen])
        have hlt_tr : ones (trace true (a0 :: a1 :: as) T) < zeros (trace true (a0 :: a1 :: as) T) := by omega
        have hne : trace true (a0 :: a1 :: as) T ≠ [] := by rw [htr_eq]; exact List.cons_ne_nil _ _
        have hlast : (trace true (a0 :: a1 :: as) T).getLast hne = false := by
          have hsp := (List.dropLast_append_getLast hne).symm
          have hc := (addCarry_final_carry_of_trace true (a0 :: a1 :: as) T (by simp [T, hAlen])).2
            _ _ hsp
          rw [hcar] at hc
          cases hl : (trace true (a0 :: a1 :: as) T).getLast hne
          · rfl
          · rw [hl] at hc; cases hc
        have hpos : 0 < ((words v.length).filter
            (fun a' => trace (!(!a1)) a' v = trace a1 as v)).card := by
          apply Finset.card_pos.mpr
          refine ⟨as, Finset.mem_filter.mpr ⟨mem_words.mpr haslen, by simp⟩⟩
        rw [card_filter_trace_eq] at hpos
        split_ifs at hpos with hcond
        · simp only [Finset.mem_filter]
          refine ⟨mem_bd0.mpr ⟨(trace true (a0 :: a1 :: as) T).dropLast, ?_, ?_, ?_⟩, hlt_tr⟩
          · rw [htr_eq]; exact hcond.1
          · have h := List.dropLast_append_getLast hne
            rw [hlast] at h; exact h.symm
          · rw [htr_eq]; exact hcond.2
        · simp at hpos
  have hS_card : S.card = ∑ u ∈ (bd0 v).filter (fun u => ones u < zeros u),
      2 ^ ((v.length + 2) - u.length) := by
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter] at hu
    obtain ⟨hubd, hult⟩ := hu
    rcases mem_bd0.mp hubd with ⟨um, hum_sub, rfl, hunot⟩
    have hne : um ++ [false] ≠ [] := by simp
    cases hu_cons : um ++ [false] with
    | nil => exact (hne hu_cons).elim
    | cons ξ u1 =>
      let F := (words v.length).filter (fun as => trace (!ξ) as v = u1)
      have hfilt_eq : (S.filter (fun A => trace true A T = ξ :: u1)) =
          F.image (fun as => false :: (!ξ) :: as) ∪ F.image (fun as => true :: (!ξ) :: as) := by
        ext A
        simp only [S, F, Finset.mem_filter, Finset.mem_union, Finset.mem_image, mem_words]
        constructor
        · rintro ⟨⟨hAlen, _, _⟩, htr⟩
          cases A with
          | nil => simp at hAlen
          | cons a0 rest =>
            cases rest with
            | nil => simp at hAlen
            | cons a1 as =>
              simp only [T, trace, ↓reduceIte, Bool.true_eq_false, List.cons.injEq] at htr
              have ha1 : a1 = !ξ := by cases a1 <;> cases ξ <;> simp_all
              subst ha1
              cases a0
              · left; exact ⟨as, ⟨by simp at hAlen ⊢; omega, by simpa using htr.2⟩, rfl⟩
              · right; exact ⟨as, ⟨by simp at hAlen ⊢; omega, by simpa using htr.2⟩, rfl⟩
        · rintro (⟨as, ⟨haslen, htr1⟩, rfl⟩ | ⟨as, ⟨haslen, htr1⟩, rfl⟩)
          · have hAlen : (false :: (!ξ) :: as).length = v.length + 2 := by simp [haslen]
            have htr : trace true (false :: (!ξ) :: as) T = ξ :: u1 := by simp [T, trace, htr1]
            have hcar : (addCarry true (false :: (!ξ) :: as) T).2 = true := by
              have h := (addCarry_final_carry_of_trace true (false :: (!ξ) :: as) T (by simp [T, hAlen])).2
                um false (htr.trans hu_cons.symm)
              simpa using h
            have hwt := addCarry_ones_trace true (false :: (!ξ) :: as) T (by simp [T, hAlen])
            rw [htr, ← hu_cons] at hwt
            exact ⟨⟨hAlen, hcar, by omega⟩, htr⟩
          · have hAlen : (true :: (!ξ) :: as).length = v.length + 2 := by simp [haslen]
            have htr : trace true (true :: (!ξ) :: as) T = ξ :: u1 := by simp [T, trace, htr1]
            have hcar : (addCarry true (true :: (!ξ) :: as) T).2 = true := by
              have h := (addCarry_final_carry_of_trace true (true :: (!ξ) :: as) T (by simp [T, hAlen])).2
                um false (htr.trans hu_cons.symm)
              simpa using h
            have hwt := addCarry_ones_trace true (true :: (!ξ) :: as) T (by simp [T, hAlen])
            rw [htr, ← hu_cons] at hwt
            exact ⟨⟨hAlen, hcar, by omega⟩, htr⟩
      have hdisj : Disjoint (F.image (fun as => false :: (!ξ) :: as))
          (F.image (fun as => true :: (!ξ) :: as)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        cases h
      rw [hfilt_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2)]
      simp only [F, card_filter_trace_eq]
      have hcond : List.Sublist (ξ :: u1).dropLast v ∧ ¬ List.Sublist (ξ :: u1) v := by
        rw [← hu_cons]
        exact ⟨by simpa using hum_sub, hunot⟩
      simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte]
      have hlen_u : u1.length = um.length := by
        have := congrArg List.length hu_cons
        simp at this; omega
      have hlen_le : um.length ≤ v.length := hum_sub.length_le
      have hexp : v.length + 2 - (ξ :: u1).length = (v.length - u1.length) + 1 := by
        simp; omega
      rw [hexp, pow_succ']; ring
  rw [hS_card, Nat.cast_sum, Finset.sum_div]
  rw [B0, phiNeg_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [ω, phiNeg_single]
  split_ifs with hlt
  · have hlen_le : u.length ≤ v.length + 2 := by
      rcases mem_bd0.mp hu with ⟨um, hum_sub, rfl, _⟩
      have := hum_sub.length_le
      simp at this ⊢; omega
    simp only [Int.cast_one, zeros_add_ones]
    have hpow : (2 : ℚ) ^ (v.length + 2) = (2 : ℚ) ^ (v.length + 2 - u.length) * (2 : ℚ) ^ u.length := by
      rw [← pow_add, Nat.sub_add_cancel hlen_le]
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp
  · simp

/-! ### Reduction from Tu-Deng count to cyclic carry solutions (Lemmas 3.1, 3.2 & Prop 3.4) -/

theorem tu_deng_count_le_of_rotated {k : ℕ} (hk : 2 ≤ k) (t : ZMod (2 ^ k - 1))
    (v : List Bool) (ht_bits : toBits k t.val = true :: false :: v) :
    haveI : NeZero (2 ^ k - 1) := ⟨by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega⟩
    (Finset.univ.filter (fun a : ZMod (2 ^ k - 1) =>
      (Nat.digits 2 a.val).sum + (Nat.digits 2 (t - a).val).sum ≤ k - 1)).card ≤ 2 ^ (k - 1) := by
  have hNpos : 3 ≤ 2 ^ k - 1 := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have : NeZero (2 ^ k - 1) := ⟨by omega⟩
  let N := 2 ^ k - 1
  have hN_add : N + 1 = 2 ^ k := by omega
  have hvlen : v.length + 2 = k := by
    have h := congrArg List.length ht_bits
    simp [toBits_length] at h
    omega
  let T := true :: false :: v
  have hTlen : T.length = k := by simp [T, hvlen]
  have ht_lt : t.val < N := ZMod.val_lt t
  have ht_from : fromBits T = t.val := by
    dsimp only [T]
    rw [← ht_bits, fromBits_toBits_of_lt (by omega)]
  have ht_pos : 0 < t.val := by
    rw [← ht_from]
    simp [T, fromBits]
  let S_orig := Finset.univ.filter (fun a : ZMod N =>
    (Nat.digits 2 a.val).sum + (Nat.digits 2 (t - a).val).sum ≤ k - 1)
  let S0 := (words k).filter (fun A =>
    (addCarry false A T).2 = false ∧ ones (addCarry false A T).1 < ones A)
  let S1 := (words k).filter (fun A =>
    (addCarry true A T).2 = true ∧ ones (addCarry true A T).1 < ones A)
  -- Map each `a ∈ S_orig` injectively into `S0 ⊕ S1` via `A = toBits k (N - a.val)`
  let f : ZMod N → Bool × List Bool := fun a =>
    (decide (N ≤ (N - a.val) + t.val), toBits k (N - a.val))
  let Target := (S0.image (fun A => (false, A))) ∪ (S1.image (fun A => (true, A)))
  have hcard_le : S_orig.card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, S_orig, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have ha_lt : a.val < N := ZMod.val_lt a
      set A := toBits k (N - a.val)
      have hAlen : A.length = k := toBits_length k (N - a.val)
      have hA_val : fromBits A = N - a.val := fromBits_toBits_of_lt (by omega)
      have hA_ones : ones A = k - (Nat.digits 2 a.val).sum := by
        have hnot : (toBits k a.val).map (!·) = A := by
          have h1 := fromBits_map_not (toBits k a.val)
          rw [toBits_length, fromBits_toBits_of_lt (by omega)] at h1
          have h2 : fromBits ((toBits k a.val).map (!·)) = N - a.val := by omega
          have h3 := toBits_fromBits ((toBits k a.val).map (!·))
          rw [List.length_map, toBits_length, h2] at h3
          exact h3.symm
        rw [← hnot]
        have hsum := ones_map_not (toBits k a.val)
        rw [toBits_length, ones_toBits_eq_digits_sum (by omega)] at hsum
        omega
      have hsub_val : (t - a).val =
          if N ≤ (N - a.val) + t.val then (N - a.val) + t.val - N else (N - a.val) + t.val := by
        have hmod : ((t - a).val : ℕ) = ((N - a.val) + t.val) % N := by
          have hz : (t - a : ZMod N) = (((N - a.val) + t.val : ℕ) : ZMod N) := by
            push_cast
            rw [Nat.cast_sub (le_of_lt ha_lt), ZMod.natCast_self, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val]
            ring
          rw [hz, ZMod.val_natCast]
        rw [hmod]
        split_ifs with hge
        · have hlt2 : (N - a.val) + t.val - N < N := by omega
          rw [← Nat.mod_eq_of_lt hlt2]
          conv_lhs => rw [show (N - a.val) + t.val = ((N - a.val) + t.val - N) + N by omega]
          rw [Nat.add_mod_right]
        · exact Nat.mod_eq_of_lt (by omega)
      simp only [Finset.mem_coe, Target, Finset.mem_union, Finset.mem_image, f]
      by_cases hge : N ≤ (N - a.val) + t.val
      · right
        refine ⟨A, ?_, by simp [A, hge]⟩
        simp only [S1, Finset.mem_filter, mem_words]
        have harith := addCarry_arith true A T (by omega)
        rw [hA_val, ht_from, hAlen] at harith
        have hB_lt : fromBits (addCarry true A T).1 < 2 ^ k := by
          have := fromBits_lt (addCarry true A T).1
          rwa [addCarry_length true A T (by omega), hAlen] at this
        have hcar : (addCarry true A T).2 = true := by
          cases h : (addCarry true A T).2
          · rw [h] at harith; simp at harith; omega
          · rfl
        have hB_val : fromBits (addCarry true A T).1 = (t - a).val := by
          rw [hcar] at harith
          simp only [Bool.toNat_true, mul_one] at harith
          simp only [hge, ↓reduceIte] at hsub_val
          omega
        have hB_ones : ones (addCarry true A T).1 = (Nat.digits 2 (t - a).val).sum := by
          have hB_eq : (addCarry true A T).1 = toBits k (t - a).val := by
            have h1 := toBits_fromBits (addCarry true A T).1
            rw [addCarry_length true A T (by omega), hAlen, hB_val] at h1
            exact h1.symm
          rw [hB_eq, ones_toBits_eq_digits_sum (by have := ZMod.val_lt (t - a); omega)]
        exact ⟨hAlen, hcar, by omega⟩
      · left
        refine ⟨A, ?_, by simp [A, hge]⟩
        simp only [S0, Finset.mem_filter, mem_words]
        have harith := addCarry_arith false A T (by omega)
        rw [hA_val, ht_from, hAlen] at harith
        have hB_lt : fromBits (addCarry false A T).1 < 2 ^ k := by
          have := fromBits_lt (addCarry false A T).1
          rwa [addCarry_length false A T (by omega), hAlen] at this
        have hcar : (addCarry false A T).2 = false := by
          cases h : (addCarry false A T).2
          · rfl
          · rw [h] at harith; simp at harith; omega
        have hB_val : fromBits (addCarry false A T).1 = (t - a).val := by
          rw [hcar] at harith
          simp only [Bool.toNat_false, mul_zero, add_zero] at harith
          simp only [hge, ↓reduceIte] at hsub_val
          omega
        have hB_ones : ones (addCarry false A T).1 = (Nat.digits 2 (t - a).val).sum := by
          have hB_eq : (addCarry false A T).1 = toBits k (t - a).val := by
            have h1 := toBits_fromBits (addCarry false A T).1
            rw [addCarry_length false A T (by omega), hAlen, hB_val] at h1
            exact h1.symm
          rw [hB_eq, ones_toBits_eq_digits_sum (by have := ZMod.val_lt (t - a); omega)]
        exact ⟨hAlen, hcar, by omega⟩
    · intro a₁ _ a₂ _ heq
      simp only [f, Prod.mk.injEq] at heq
      have h1 := congrArg fromBits heq.2
      have ha₁ : a₁.val < N := ZMod.val_lt a₁
      have ha₂ : a₂.val < N := ZMod.val_lt a₂
      rw [fromBits_toBits_of_lt (by omega), fromBits_toBits_of_lt (by omega)] at h1
      exact ZMod.val_injective N (by omega)
  have hTarget_card : Target.card ≤ S0.card + S1.card := by
    calc Target.card
        ≤ (S0.image (fun A => (false, A))).card + (S1.image (fun A => (true, A))).card :=
          Finset.card_union_le _ _
      _ ≤ S0.card + S1.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
  -- Now use `card_cyclic_c0_false`, `card_cyclic_c0_true`, and `phiNeg_C_le_half`!
  have hq : ((S0.card + S1.card : ℕ) : ℚ) / (2 : ℚ) ^ k ≤ 1 / 2 := by
    rw [Nat.cast_add, add_div, ← hvlen]
    have h0 := card_cyclic_c0_false v
    have h1 := card_cyclic_c0_true v
    have hS0 : S0 = (words (v.length + 2)).filter (fun A =>
        (addCarry false A (true :: false :: v)).2 = false ∧
        ones (addCarry false A (true :: false :: v)).1 < ones A) := by
      simp [S0, T, hvlen]
    have hS1 : S1 = (words (v.length + 2)).filter (fun A =>
        (addCarry true A (true :: false :: v)).2 = true ∧
        ones (addCarry true A (true :: false :: v)).1 < ones A) := by
      simp [S1, T, hvlen]
    rw [hS0, hS1, h0, h1, ← phiNeg_add]
    exact phiNeg_C_le_half v
  have hnat : S0.card + S1.card ≤ 2 ^ (k - 1) := by
    have hpow : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ']
    have hmul : ((S0.card + S1.card : ℕ) : ℚ) ≤ (2 : ℚ) ^ (k - 1) := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      have h1 := (div_le_iff₀ hpos).mp hq
      rw [hpow] at h1
      linarith
    exact_mod_cast hmul
  exact (hcard_le.trans hTarget_card).trans hnat

end TuDeng
