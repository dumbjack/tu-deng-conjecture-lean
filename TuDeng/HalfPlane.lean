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

public import TuDeng.Boundary

@[expose] public section

namespace TuDeng

/-! ### Lexicographic order on binary words (`false < true`, proper prefix is smaller) -/

def wordLt : List Bool → List Bool → Prop := List.Lex (· < ·)

instance : DecidableRel wordLt := fun a b => by
  unfold wordLt
  infer_instance

lemma wordLt_trans {a b c : List Bool} (h1 : wordLt a b) (h2 : wordLt b c) : wordLt a c := by
  induction h1 generalizing c with
  | nil =>
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hab =>
    cases h2 with
    | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
    | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
    cases h2 with
    | rel hbc => exact List.Lex.rel hbc
    | cons h2' => exact List.Lex.cons (ih h2')

lemma wordLt_append_left (p : List Bool) {u v : List Bool} (h : wordLt u v) :
    wordLt (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons c p ih => exact List.Lex.cons ih

/-- Lemma 6.1: Deleting one `true` strictly decreases the word in lexicographic order. -/
lemma wordLt_delete_true (a b : List Bool) : wordLt (a ++ b) (a ++ true :: b) := by
  apply wordLt_append_left
  induction b with
  | nil => exact List.Lex.nil
  | cons c b ih =>
    cases c
    · exact List.Lex.rel (by decide)
    · exact List.Lex.cons ih

/-! ### Zero-headed directional boundaries `R0`, `R1` and Lemma 5.1 -/

def bd0Zero (v : List Bool) : Finset (List Bool) :=
  (bd0 v).filter (fun w => w.head? = some false)

def bd1Zero (v : List Bool) : Finset (List Bool) :=
  (bd1 v).filter (fun w => w.head? = some false)

noncomputable def R0 (v : List Bool) : Poly := ∑ w ∈ bd0Zero v, ω w
noncomputable def R1 (v : List Bool) : Poly := ∑ w ∈ bd1Zero v, ω w

lemma bd0Zero_nil : bd0Zero [] = {[false]} := by
  ext w; simp [bd0Zero, bd0_nil]; rintro rfl; rfl

lemma bd1Zero_nil : bd1Zero [] = ∅ := by
  ext w; simp [bd1Zero, bd1_nil]; rintro rfl; decide

lemma R0_nil : R0 [] = X := by
  simp [R0, bd0Zero_nil, ω_singleton_false]

lemma R1_nil : R1 [] = 0 := by
  simp [R1, bd1Zero_nil]

private lemma head?_append_of_ne_nil {u v : List Bool} (hu : u ≠ []) :
    (u ++ v).head? = u.head? := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons c u => rfl

private lemma ne_nil_of_mem_bd0 {w v : List Bool} (hw : w ∈ bd0 v) : w ≠ [] := by
  rcases mem_bd0.mp hw with ⟨x, _, rfl, _⟩
  simp

private lemma ne_nil_of_mem_bd1 {w v : List Bool} (hw : w ∈ bd1 v) : w ≠ [] := by
  rcases mem_bd1.mp hw with ⟨x, _, rfl, _⟩
  simp

private lemma filter_head?_image_concat (S : Finset (List Bool)) (hne : ∀ u ∈ S, u ≠ [])
    (b : Bool) :
    (S.image (· ++ [b])).filter (fun w => w.head? = some false) =
      (S.filter (fun u => u.head? = some false)).image (· ++ [b]) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hhead⟩
    rw [head?_append_of_ne_nil (hne u hu)] at hhead
    exact ⟨u, ⟨hu, hhead⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hhead⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rw [head?_append_of_ne_nil (hne u hu)]
    exact hhead

lemma bd0Zero_concat_false (v : List Bool) :
    bd0Zero (v ++ [false]) = (bd0Zero v).image (· ++ [false]) := by
  unfold bd0Zero
  rw [bd0_concat_false, filter_head?_image_concat _ (fun _ h => ne_nil_of_mem_bd0 h)]

lemma bd1Zero_concat_false (v : List Bool) :
    bd1Zero (v ++ [false]) = bd1Zero v ∪ (bd0Zero v).image (· ++ [true]) := by
  unfold bd1Zero bd0Zero
  rw [bd1_concat_false, Finset.filter_union,
    filter_head?_image_concat _ (fun _ h => ne_nil_of_mem_bd0 h)]

lemma bd0Zero_concat_true (v : List Bool) :
    bd0Zero (v ++ [true]) = bd0Zero v ∪ (bd1Zero v).image (· ++ [false]) := by
  unfold bd0Zero bd1Zero
  rw [bd0_concat_true, Finset.filter_union,
    filter_head?_image_concat _ (fun _ h => ne_nil_of_mem_bd1 h)]

lemma bd1Zero_concat_true (v : List Bool) :
    bd1Zero (v ++ [true]) = (bd1Zero v).image (· ++ [true]) := by
  unfold bd1Zero
  rw [bd1_concat_true, filter_head?_image_concat _ (fun _ h => ne_nil_of_mem_bd1 h)]

lemma R0_concat_false (v : List Bool) : R0 (v ++ [false]) = X * R0 v := by
  simp only [R0, bd0Zero_concat_false, sum_ω_image_concat_false]

lemma R1_concat_false (v : List Bool) : R1 (v ++ [false]) = Y * R0 v + R1 v := by
  have hdisj : Disjoint (bd1Zero v) ((bd0Zero v).image (· ++ [true])) :=
    (disjoint_bd1_image_bd0 v).mono (Finset.filter_subset _ _)
      (Finset.image_subset_image (Finset.filter_subset _ _))
  simp only [R1, bd1Zero_concat_false, Finset.sum_union hdisj, sum_ω_image_concat_true, R0,
    add_comm]

lemma R0_concat_true (v : List Bool) : R0 (v ++ [true]) = R0 v + X * R1 v := by
  have hdisj : Disjoint (bd0Zero v) ((bd1Zero v).image (· ++ [false])) :=
    (disjoint_bd0_image_bd1 v).mono (Finset.filter_subset _ _)
      (Finset.image_subset_image (Finset.filter_subset _ _))
  simp only [R0, bd0Zero_concat_true, Finset.sum_union hdisj, sum_ω_image_concat_false, R1]

lemma R1_concat_true (v : List Bool) : R1 (v ++ [true]) = Y * R1 v := by
  simp only [R1, bd1Zero_concat_true, sum_ω_image_concat_true]

def truePos (v : List Bool) : Finset ℕ :=
  (Finset.range v.length).filter (fun i => v[i]? = some true)

lemma truePos_concat_false (v : List Bool) : truePos (v ++ [false]) = truePos v := by
  ext i
  simp only [truePos, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hi, hget⟩
    by_cases hlt : i < v.length
    · rw [List.getElem?_append_left hlt] at hget
      exact ⟨hlt, hget⟩
    · have heq : i = v.length := by omega
      subst heq
      simp at hget
  · rintro ⟨hi, hget⟩
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_left hi]
    exact hget

lemma truePos_concat_true (v : List Bool) :
    truePos (v ++ [true]) = insert v.length (truePos v) := by
  ext i
  simp only [truePos, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
    List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hi, hget⟩
    by_cases hlt : i < v.length
    · right
      rw [List.getElem?_append_left hlt] at hget
      exact ⟨hlt, hget⟩
    · left; omega
  · rintro (rfl | ⟨hi, hget⟩)
    · exact ⟨by omega, by simp⟩
    · refine ⟨by omega, ?_⟩
      rw [List.getElem?_append_left hi]
      exact hget

lemma not_mem_truePos_length (v : List Bool) : v.length ∉ truePos v := by
  simp [truePos]

/-- Lemma 5.1: `U'` and `H'` as sums over `true` positions of `v`. -/
lemma UH'_eq_sum (v : List Bool) :
    U' v = ∑ i ∈ truePos v, ω (v.take i) * R0 (v.drop (i + 1)) ∧
    H' v = ∑ i ∈ truePos v, ω (v.take i) * R1 (v.drop (i + 1)) := by
  induction v using List.reverseRecOn with
  | nil =>
    simp [U'_nil, H'_nil, truePos]
  | append_singleton v b ih =>
    obtain ⟨ihU, ihH⟩ := ih
    cases b
    · rw [U'_concat_false, H'_concat_false, truePos_concat_false, ihU, ihH]
      have htake : ∀ i ∈ truePos v, (v ++ [false]).take i = v.take i := fun i hi => by
        have hlt : i < v.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        exact List.take_append_of_le_length (le_of_lt hlt)
      have hdrop : ∀ i ∈ truePos v, (v ++ [false]).drop (i + 1) = v.drop (i + 1) ++ [false] :=
        fun i hi => by
          have hlt : i < v.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          rw [List.drop_append_of_le_length (by omega)]
      constructor
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htake i hi, hdrop i hi, R0_concat_false]; ring
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htake i hi, hdrop i hi, R1_concat_false]; ring
    · rw [U'_concat_true, H'_concat_true, truePos_concat_true, ihU, ihH,
        Finset.sum_insert (not_mem_truePos_length v),
        Finset.sum_insert (not_mem_truePos_length v)]
      have htake : ∀ i ∈ truePos v, (v ++ [true]).take i = v.take i := fun i hi => by
        have hlt : i < v.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        exact List.take_append_of_le_length (le_of_lt hlt)
      have hdrop : ∀ i ∈ truePos v, (v ++ [true]).drop (i + 1) = v.drop (i + 1) ++ [true] :=
        fun i hi => by
          have hlt : i < v.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          rw [List.drop_append_of_le_length (by omega)]
      have ht_len : (v ++ [true]).take v.length = v := by simp
      have hd_len : (v ++ [true]).drop (v.length + 1) = [] := by
        rw [List.drop_eq_nil_iff]; simp
      constructor
      · rw [ht_len, hd_len, R0_nil, show ω v * X = dPoly v by simp [dPoly, mul_comm]]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, add_comm (dPoly v)]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htake i hi, hdrop i hi, R0_concat_true]; ring
      · rw [ht_len, hd_len, R1_nil, mul_zero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htake i hi, hdrop i hi, R1_concat_true]; ring

/-! ### Lemma 5.2, Proposition 5.3, Lemma 5.4 -/

/-- Lemma 5.2: If `r` begins with `false` and `a ++ r <+ a ++ true :: s`, then `r <+ s`. -/
lemma sublist_suffix_of_head_false {a r s : List Bool}
    (hr : r.head? = some false) (h : List.Sublist (a ++ r) (a ++ true :: s)) :
    List.Sublist r s := by
  induction a with
  | nil =>
    cases r with
    | nil => simp at hr
    | cons c r' =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      simp only [List.nil_append] at h
      cases h with
      | cons _ h' => exact h'
  | cons c a ih =>
    simp only [List.cons_append] at h
    exact ih (List.cons_sublist_cons.mp h)

def Hset (v : List Bool) : Finset (List Bool) :=
  (bd1 v).filter (fun y => wordLt y v)

def Lset (v : List Bool) : Finset (List Bool) :=
  D v ∪ Hset v

lemma disjoint_D_Hset (v : List Bool) : Disjoint (D v) (Hset v) :=
  (disjoint_D_bd1 v).mono_right (Finset.filter_subset _ _)

private lemma list_split_at_true {v : List Bool} {i : ℕ} (hi : i ∈ truePos v) :
    v = v.take i ++ true :: v.drop (i + 1) := by
  have hlt : i < v.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hget : v[i]? = some true := (Finset.mem_filter.mp hi).2
  have hget' : v[i] = true := by
    rw [List.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  have h1 := (List.take_append_drop i v).symm
  have h2 : v.drop i = v[i] :: v.drop (i + 1) := List.drop_eq_getElem_cons hlt
  conv_lhs => rw [h1, h2, hget']

private lemma first_diff_of_wordLt_not_prefix {y v : List Bool}
    (hlt : wordLt y v) (hnot : ¬ List.Sublist y v) :
    ∃ i ∈ truePos v, ∃ x, y = v.take i ++ x ∧ x.head? = some false := by
  induction hlt with
  | nil =>
    exact (hnot (List.nil_sublist _)).elim
  | @rel a l₁ b l₂ hab =>
    have ha : a = false := by cases a <;> cases b <;> revert hab <;> decide
    have hb : b = true := by cases a <;> cases b <;> revert hab <;> decide
    subst ha hb
    refine ⟨0, by simp [truePos], false :: l₁, by simp, rfl⟩
  | @cons a l₁ l₂ hlt' ih =>
    have hnot' : ¬ List.Sublist l₁ l₂ := fun h => hnot (h.cons_cons a)
    obtain ⟨i, hi, x, hyl, hxhead⟩ := ih hnot'
    refine ⟨i + 1, ?_, x, ?_, hxhead⟩
    · simp only [truePos, Finset.mem_filter, Finset.mem_range, List.length_cons] at hi ⊢
      exact ⟨by omega, hi.2⟩
    · simp [hyl]

private lemma wordLt_first_diff_unique {v : List Bool} {i₁ i₂ : ℕ} {x₁ x₂ : List Bool}
    (hi₁ : i₁ ∈ truePos v) (hi₂ : i₂ ∈ truePos v)
    (hx₁ : x₁.head? = some false) (hx₂ : x₂.head? = some false)
    (heq : v.take i₁ ++ x₁ = v.take i₂ ++ x₂) :
    i₁ = i₂ ∧ x₁ = x₂ := by
  have hlt₁ : i₁ < v.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1)
  have hlt₂ : i₂ < v.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1)
  have hg₁ : v[i₁]? = some true := (Finset.mem_filter.mp hi₁).2
  have hg₂ : v[i₂]? = some true := (Finset.mem_filter.mp hi₂).2
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hgetL : (v.take i₁ ++ x₁)[i₁]? = some false := by
        rw [List.getElem?_append_right (by simp)]
        rw [List.length_take_of_le (le_of_lt hlt₁), Nat.sub_self]
        cases x₁ with
        | nil => simp at hx₁
        | cons c r => simp_all
      have hgetR : (v.take i₂ ++ x₂)[i₁]? = some true := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
        exact hg₁
      rw [heq] at hgetL
      rw [hgetL] at hgetR
      cases hgetR
    · have hgetR : (v.take i₂ ++ x₂)[i₂]? = some false := by
        rw [List.getElem?_append_right (by simp)]
        rw [List.length_take_of_le (le_of_lt hlt₂), Nat.sub_self]
        cases x₂ with
        | nil => simp at hx₂
        | cons c r => simp_all
      have hgetL : (v.take i₁ ++ x₁)[i₂]? = some true := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
        exact hg₂
      rw [heq] at hgetL
      rw [hgetL] at hgetR
      cases hgetR
  subst hi_eq
  exact ⟨rfl, List.append_cancel_left heq⟩

/-- Proposition 5.3: `H' v` enumerates `Hset v`, and `I v + H' v` enumerates `Lset v`. -/
lemma H'_eq_sum_Hset (v : List Bool) : H' v = ∑ y ∈ Hset v, ω y := by
  rw [(UH'_eq_sum v).2]
  simp only [R1, Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => v.take p.1 ++ p.2) ?_ ?_ ?_ ?_
  · intro ⟨i, x⟩ hp
    simp only [Finset.mem_sigma, bd1Zero, Finset.mem_filter] at hp
    obtain ⟨hi, ⟨hxbd, hxhead⟩⟩ := hp
    rcases mem_bd1.mp hxbd with ⟨xm, hxm_sub, rfl, hx_not⟩
    have hv : v = v.take i ++ true :: v.drop (i + 1) := list_split_at_true hi
    simp only [Hset, Finset.mem_filter, mem_bd1]
    refine ⟨⟨v.take i ++ xm, ?_, by simp [List.append_assoc], ?_⟩, ?_⟩
    · conv_rhs => rw [hv]
      exact (List.Sublist.refl (v.take i)).append (hxm_sub.cons true)
    · intro hsub
      conv_rhs at hsub => rw [hv]
      exact hx_not (sublist_suffix_of_head_false hxhead hsub)
    · conv_rhs => rw [hv]
      apply wordLt_append_left
      cases hxm : xm ++ [true] with
      | nil => simp at hxm
      | cons c rest =>
        rw [hxm] at hxhead
        simp only [List.head?_cons, Option.some.injEq] at hxhead
        subst hxhead
        exact List.Lex.rel (by decide)
  · intro ⟨i₁, x₁⟩ hp₁ ⟨i₂, x₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, bd1Zero, Finset.mem_filter] at hp₁ hp₂
    obtain ⟨hi, hx⟩ := wordLt_first_diff_unique hp₁.1 hp₂.1 hp₁.2.2 hp₂.2.2 heq
    subst hi hx; rfl
  · intro y hy
    simp only [Hset, Finset.mem_filter] at hy
    obtain ⟨hybd, hylt⟩ := hy
    rcases mem_bd1.mp hybd with ⟨ym, hym_sub, rfl, hynot⟩
    obtain ⟨i, hi, x, hy_eq, hxhead⟩ := first_diff_of_wordLt_not_prefix hylt hynot
    have hv : v = v.take i ++ true :: v.drop (i + 1) := list_split_at_true hi
    -- `x` starts with `false` and ends with `true`, so `x = xm ++ [true]` with `xm` nonempty
    have hx_ne_nil : x ≠ [] := by intro h; simp [h] at hxhead
    have hx_last : x.getLast hx_ne_nil = true := by
      have h1 := congrArg List.getLast? hy_eq
      simp [List.getLast?_append_of_ne_nil _ hx_ne_nil, List.getLast?_eq_some_getLast hx_ne_nil] at h1
      exact h1
    let xm := x.dropLast
    have hx_eq : x = xm ++ [true] := by
      have h := List.dropLast_append_getLast hx_ne_nil
      rw [hx_last] at h
      exact h.symm
    have hym_eq : ym = v.take i ++ xm := by
      rw [hx_eq, ← List.append_assoc] at hy_eq
      exact List.append_inj_left' hy_eq rfl
    have hxm_ne_nil : xm ≠ [] := by
      intro h
      rw [h, List.nil_append] at hx_eq
      rw [hx_eq] at hxhead
      simp at hxhead
    have hxm_head : xm.head? = some false := by
      rw [hx_eq, head?_append_of_ne_nil hxm_ne_nil] at hxhead
      exact hxhead
    have hxm_sub : List.Sublist xm (v.drop (i + 1)) := by
      rw [hym_eq] at hym_sub
      conv_rhs at hym_sub => rw [hv]
      exact sublist_suffix_of_head_false hxm_head hym_sub
    have hx_not_sub : ¬ List.Sublist x (v.drop (i + 1)) := by
      intro hsub
      apply hynot
      rw [hy_eq]
      conv_rhs => rw [hv]
      exact (List.Sublist.refl (v.take i)).append (hsub.cons true)
    refine ⟨⟨i, x⟩, ?_, hy_eq.symm⟩
    simp only [Finset.mem_sigma, bd1Zero, Finset.mem_filter]
    exact ⟨hi, mem_bd1.mpr ⟨xm, hxm_sub, hx_eq, hx_not_sub⟩, hxhead⟩
  · intro ⟨i, x⟩ _
    exact (ω_append (v.take i) x).symm

lemma I_add_H'_eq_sum_Lset (v : List Bool) : I v + H' v = ∑ y ∈ Lset v, ω y := by
  rw [I, H'_eq_sum_Hset, Lset, Finset.sum_union (disjoint_D_Hset v)]

/-- Lemma 5.4: Every word in `Lset v` has at most `ones v` ones. -/
lemma ones_le_of_mem_Lset {v y : List Bool} (hy : y ∈ Lset v) : ones y ≤ ones v := by
  simp only [Lset, Finset.mem_union] at hy
  rcases hy with hD | hH
  · exact ones_le_of_sublist (mem_D.mp hD)
  · simp only [Hset, Finset.mem_filter] at hH
    obtain ⟨hybd, hylt⟩ := hH
    rcases mem_bd1.mp hybd with ⟨ym, hym_sub, rfl, hynot⟩
    obtain ⟨i, hi, x, hy_eq, hxhead⟩ := first_diff_of_wordLt_not_prefix hylt hynot
    have hv : v = v.take i ++ true :: v.drop (i + 1) := list_split_at_true hi
    have hx_ne_nil : x ≠ [] := by intro h; simp [h] at hxhead
    have hx_last : x.getLast hx_ne_nil = true := by
      have h1 := congrArg List.getLast? hy_eq
      simp [List.getLast?_append_of_ne_nil _ hx_ne_nil, List.getLast?_eq_some_getLast hx_ne_nil] at h1
      exact h1
    let xm := x.dropLast
    have hx_eq : x = xm ++ [true] := by
      have h := List.dropLast_append_getLast hx_ne_nil
      rw [hx_last] at h
      exact h.symm
    have hym_eq : ym = v.take i ++ xm := by
      rw [hx_eq, ← List.append_assoc] at hy_eq
      exact List.append_inj_left' hy_eq rfl
    have hxm_ne_nil : xm ≠ [] := by
      intro h; rw [h, List.nil_append] at hx_eq; rw [hx_eq] at hxhead; simp at hxhead
    have hxm_head : xm.head? = some false := by
      rw [hx_eq, head?_append_of_ne_nil hxm_ne_nil] at hxhead; exact hxhead
    have hxm_sub : List.Sublist xm (v.drop (i + 1)) := by
      rw [hym_eq] at hym_sub
      conv_rhs at hym_sub => rw [hv]
      exact sublist_suffix_of_head_false hxm_head hym_sub
    have h1 : ones (ym ++ [true]) = ones (v.take i) + ones xm + 1 := by
      rw [hym_eq, ones_append, ones_append]; simp [ones]
    have h2 : ones v = ones (v.take i) + 1 + ones (v.drop (i + 1)) := by
      conv_lhs => rw [hv]
      rw [ones_append, ones_cons]; simp; omega
    have h3 : ones xm ≤ ones (v.drop (i + 1)) := ones_le_of_sublist hxm_sub
    omega

/-! ### Proposition 6.2 & Corollary 6.3: One-sided deletion -/

/-- Proposition 6.2: `Lset v` is closed under deleting one occurrence of `true`. -/
lemma delete_true_mem_Lset {v a b : List Bool} (hy : a ++ true :: b ∈ Lset v) :
    a ++ b ∈ Lset v := by
  simp only [Lset, Finset.mem_union] at hy ⊢
  rcases hy with hD | hH
  · left
    rw [mem_D] at hD ⊢
    exact ((List.Sublist.refl a).append (List.Sublist.cons true (List.Sublist.refl b))).trans hD
  · simp only [Hset, Finset.mem_filter] at hH
    obtain ⟨hybd, hylt⟩ := hH
    rcases mem_bd1.mp hybd with ⟨ym, hym_sub, hy_eq, _⟩
    cases b with
    | nil =>
      left
      have ha : a = ym := by
        have h1 : a ++ [true] = ym ++ [true] := hy_eq
        exact List.append_inj_left' h1 rfl
      rw [List.append_nil, ha, mem_D]
      exact hym_sub
    | cons c b' =>
      have hb_ne : (c :: b') ≠ [] := List.cons_ne_nil c b'
      have hb_last : (c :: b').getLast hb_ne = true := by
        have h1 := congrArg List.getLast? hy_eq
        have hne2 : (true :: c :: b') ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_append_of_ne_nil _ hne2, List.getLast?_cons_cons] at h1
        simp [List.getLast?_eq_some_getLast hb_ne] at h1
        exact h1
      let bm := (c :: b').dropLast
      have hb_eq : c :: b' = bm ++ [true] := by
        have h := List.dropLast_append_getLast hb_ne
        rw [hb_last] at h
        exact h.symm
      have hym_eq : a ++ true :: bm = ym := by
        have h1 : (a ++ true :: bm) ++ [true] = ym ++ [true] := by
          rw [List.append_assoc, List.cons_append, ← hb_eq]
          exact hy_eq
        exact List.append_inj_left' h1 rfl
      have hzm_sub : List.Sublist (a ++ bm) v := by
        have hsub1 : List.Sublist (a ++ bm) (a ++ true :: bm) :=
          (List.Sublist.refl a).append (List.Sublist.cons true (List.Sublist.refl bm))
        rw [hym_eq] at hsub1
        exact hsub1.trans hym_sub
      by_cases hzD : List.Sublist (a ++ c :: b') v
      · left; exact mem_D.mpr hzD
      · right
        simp only [Hset, Finset.mem_filter]
        refine ⟨mem_bd1.mpr ⟨a ++ bm, hzm_sub, ?_, hzD⟩,
          wordLt_trans (wordLt_delete_true a (c :: b')) hylt⟩
        rw [List.append_assoc, ← hb_eq]

def Lcount (v : List Bool) (a b : ℕ) : ℕ :=
  ((Lset v).filter (fun y => zeros y = a ∧ ones y = b)).card

/-- Corollary 6.3: `b * j_{a,b} ≤ (a + b) * j_{a, b-1}` for `b ≥ 1`. -/
lemma Lcount_deletion_ineq (v : List Bool) (a b : ℕ) (hb : 1 ≤ b) :
    b * Lcount v a b ≤ (a + b) * Lcount v a (b - 1) := by
  let S := (Lset v).filter (fun y => zeros y = a ∧ ones y = b)
  let T := (Lset v).filter (fun z => zeros z = a ∧ ones z = b - 1)
  let P := S.sigma (fun y => (Finset.range y.length).filter (fun idx => y[idx]? = some true))
  have hP_card : P.card = b * S.card := by
    rw [Finset.card_sigma]
    have hinner : ∀ y ∈ S,
        ((Finset.range y.length).filter (fun idx => y[idx]? = some true)).card = b := by
      intro y hy
      have hones : ones y = b := (Finset.mem_filter.mp hy).2.2
      rw [← hones]
      unfold ones
      clear hy hones S T P hb a b v
      induction y with
      | nil => simp
      | cons c y ih =>
        rw [List.length_cons, List.count_cons]
        have hsplit : (Finset.range (y.length + 1)).filter (fun idx => (c :: y)[idx]? = some true) =
            (if c = true then {0} else ∅) ∪
              ((Finset.range y.length).filter (fun idx => y[idx]? = some true)).image (· + 1) := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          cases idx with
          | zero => cases c <;> simp
          | succ n =>
            cases c <;> simp
        rw [hsplit]
        have hdisj : Disjoint (if c = true then ({0} : Finset ℕ) else ∅)
            (((Finset.range y.length).filter (fun idx => y[idx]? = some true)).image (· + 1)) := by
          cases c <;> simp
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Nat.succ_injective, ih]
        cases c <;> simp [add_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ_card : (T ×ˢ Finset.range (a + b)).card = (a + b) * T.card := by
    rw [Finset.card_product, Finset.card_range, mul_comm]
  change b * S.card ≤ (a + b) * T.card
  rw [← hP_card, ← hQ_card]
  refine Finset.card_le_card_of_injOn (fun p => (p.1.eraseIdx p.2, p.2)) ?_ ?_
  · intro ⟨y, idx⟩ hp
    simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, S] at hp
    obtain ⟨⟨hyL, hyz, hyo⟩, hidx_lt, hidx_get⟩ := hp
    have hy_len : y.length = a + b := by rw [← zeros_add_ones y, hyz, hyo]
    have hsplit : y = y.take idx ++ true :: y.drop (idx + 1) := by
      have hget' : y[idx] = true := by
        rw [List.getElem?_eq_getElem hidx_lt] at hidx_get
        exact Option.some.inj hidx_get
      have h1 := (List.take_append_drop idx y).symm
      have h2 : y.drop idx = y[idx] :: y.drop (idx + 1) := List.drop_eq_getElem_cons hidx_lt
      conv_lhs => rw [h1, h2, hget']
    have herase : y.eraseIdx idx = y.take idx ++ y.drop (idx + 1) :=
      List.eraseIdx_eq_take_drop_succ y idx
    have hmemL : y.eraseIdx idx ∈ Lset v := by
      rw [herase]
      apply delete_true_mem_Lset
      rwa [← hsplit]
    have hzeros : zeros (y.eraseIdx idx) = a := by
      rw [herase, zeros_append]
      have hz := congrArg zeros hsplit
      rw [zeros_append, zeros_cons] at hz
      simp only [Bool.true_eq_false, ↓reduceIte, zero_add] at hz
      omega
    have hones : ones (y.eraseIdx idx) = b - 1 := by
      rw [herase, ones_append]
      have ho := congrArg ones hsplit
      rw [ones_append, ones_cons] at ho
      simp only [↓reduceIte] at ho
      omega
    simp only [Finset.mem_coe, Finset.mem_product, T, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hmemL, hzeros, hones⟩, by omega⟩
  · intro ⟨y₁, idx₁⟩ hp₁ ⟨y₂, idx₂⟩ hp₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨herase_eq, hidx_eq⟩ := heq
    subst hidx_eq
    simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, S] at hp₁ hp₂
    have hsplit1 : y₁ = y₁.take idx₁ ++ true :: y₁.drop (idx₁ + 1) := by
      have hget' : y₁[idx₁]'(hp₁.2.1) = true := by
        rw [List.getElem?_eq_getElem hp₁.2.1] at hp₁
        exact Option.some.inj hp₁.2.2
      have h1 := (List.take_append_drop idx₁ y₁).symm
      have h2 : y₁.drop idx₁ = y₁[idx₁]'(hp₁.2.1) :: y₁.drop (idx₁ + 1) :=
        List.drop_eq_getElem_cons hp₁.2.1
      conv_lhs => rw [h1, h2, hget']
    have hsplit2 : y₂ = y₂.take idx₁ ++ true :: y₂.drop (idx₁ + 1) := by
      have hget' : y₂[idx₁]'(hp₂.2.1) = true := by
        rw [List.getElem?_eq_getElem hp₂.2.1] at hp₂
        exact Option.some.inj hp₂.2.2
      have h1 := (List.take_append_drop idx₁ y₂).symm
      have h2 : y₂.drop idx₁ = y₂[idx₁]'(hp₂.2.1) :: y₂.drop (idx₁ + 1) :=
        List.drop_eq_getElem_cons hp₂.2.1
      conv_lhs => rw [h1, h2, hget']
    rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ] at herase_eq
    have hlen1 : (y₁.take idx₁).length = idx₁ := List.length_take_of_le (le_of_lt hp₁.2.1)
    have hlen2 : (y₂.take idx₁).length = idx₁ := List.length_take_of_le (le_of_lt hp₂.2.1)
    have htake_eq : y₁.take idx₁ = y₂.take idx₁ := by
      have h := congrArg (List.take idx₁) herase_eq
      rw [List.take_left' hlen1, List.take_left' hlen2] at h
      exact h
    have hdrop_eq : y₁.drop (idx₁ + 1) = y₂.drop (idx₁ + 1) := by
      rw [htake_eq] at herase_eq
      exact List.append_cancel_left herase_eq
    have hy_eq : y₁ = y₂ := by rw [hsplit1, hsplit2, htake_eq, hdrop_eq]
    subst hy_eq; rfl

lemma Lcount_diag_le (v : List Bool) (m : ℕ) (hm : 1 ≤ m) :
    Lcount v m m ≤ 2 * Lcount v m (m - 1) := by
  have h := Lcount_deletion_ineq v m m hm
  have h2 : m + m = 2 * m := by omega
  rw [h2, mul_comm 2 m, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

lemma Lcount_zero_zero (v : List Bool) : Lcount v 0 0 = 1 := by
  have hset : (Lset v).filter (fun y => zeros y = 0 ∧ ones y = 0) = {[]} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hz, ho⟩
      have hlen : y.length = 0 := by rw [← zeros_add_ones y, hz, ho]
      exact List.eq_nil_of_length_eq_zero hlen
    · rintro rfl
      exact ⟨Finset.mem_union_left _ (nil_mem_D v), rfl, rfl⟩
  simp [Lcount, hset]

lemma Lcount_eq_zero_of_ones_gt (v : List Bool) (a b : ℕ) (hb : ones v < b) :
    Lcount v a b = 0 := by
  rw [Lcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy hcond
  have hle := ones_le_of_mem_Lset hy
  omega

private lemma exists_sublist_of_counts (v : List Bool) (a b : ℕ)
    (ha : a ≤ zeros v) (hb : b ≤ ones v) :
    ∃ u, List.Sublist u v ∧ zeros u = a ∧ ones u = b := by
  induction v generalizing a b with
  | nil =>
    simp [zeros_nil, ones_nil] at ha hb
    subst ha hb
    exact ⟨[], List.Sublist.slnil, rfl, rfl⟩
  | cons c v ih =>
    cases c
    · rw [zeros_cons] at ha; rw [ones_cons] at hb
      simp only [↓reduceIte, Bool.false_eq_true, zero_add] at ha hb
      by_cases ha0 : a = 0
      · subst ha0
        obtain ⟨u, hu, huz, huo⟩ := ih 0 b (Nat.zero_le _) hb
        exact ⟨u, hu.cons false, huz, huo⟩
      · obtain ⟨u, hu, huz, huo⟩ := ih (a - 1) b (by omega) hb
        refine ⟨false :: u, hu.cons_cons false, ?_, ?_⟩
        · rw [zeros_cons]; simp; omega
        · rw [ones_cons]; simp [huo]
    · rw [zeros_cons] at ha; rw [ones_cons] at hb
      simp only [Bool.true_eq_false, ↓reduceIte, zero_add] at ha hb
      by_cases hb0 : b = 0
      · subst hb0
        obtain ⟨u, hu, huz, huo⟩ := ih a 0 ha (Nat.zero_le _)
        exact ⟨u, hu.cons true, huz, huo⟩
      · obtain ⟨u, hu, huz, huo⟩ := ih a (b - 1) ha (by omega)
        refine ⟨true :: u, hu.cons_cons true, ?_, ?_⟩
        · rw [zeros_cons]; simp [huz]
        · rw [ones_cons]; simp; omega

/-! ### Main Theorem of Section 6: `phiNeg (C v) ≤ 1 / 2` -/

lemma phiNeg_Λ_mul_J (v : List Bool) (M : ℕ)
    (hM : ∀ y ∈ Lset v, zeros y < M ∧ ones y < M) :
    phiNeg (Λ * (I v + H' v)) =
      (1 / 2 : ℚ) +
        ∑ m ∈ Finset.Ico 1 M,
          ((Lcount v m m : ℚ) / (2 : ℚ) ^ (2 * m + 1) -
           (Lcount v m (m - 1) : ℚ) / (2 : ℚ) ^ (2 * m)) := by
  rw [I_add_H'_eq_sum_Lset, Finset.mul_sum, phiNeg_sum]
  have hterm : ∀ y ∈ Lset v,
      phiNeg (Λ * ω y) =
        (if zeros y = ones y then 1 / (2 : ℚ) ^ (2 * zeros y + 1) else 0) -
        (if zeros y = ones y + 1 then 1 / (2 : ℚ) ^ (2 * ones y + 2) else 0) := by
    intro y _
    rw [ω, phiNeg_Λ_mul_single]
    by_cases h1 : zeros y = ones y
    · simp [h1]
    · by_cases h2 : zeros y = ones y + 1
      · simp [h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  -- Group first sum by m = zeros y (where zeros y = ones y)
  have hsum1 :
      ∑ y ∈ Lset v, (if zeros y = ones y then (1 : ℚ) / (2 : ℚ) ^ (2 * zeros y + 1) else 0) =
        ∑ m ∈ Finset.range M, (Lcount v m m : ℚ) / (2 : ℚ) ^ (2 * m + 1) := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := zeros) (t := Finset.range M)
      (fun y hy => Finset.mem_range.mpr (hM y (Finset.mem_filter.mp hy).1).1)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hfilt : ((Lset v).filter (fun y => zeros y = ones y)).filter (fun y => zeros y = m) =
        (Lset v).filter (fun y => zeros y = m ∧ ones y = m) := by
      ext y; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hy, h1⟩, h2⟩; exact ⟨hy, h2, by omega⟩
      · rintro ⟨hy, h1, h2⟩; exact ⟨⟨hy, by omega⟩, h1⟩
    rw [hfilt]
    have hconst : ∀ y ∈ (Lset v).filter (fun y => zeros y = m ∧ ones y = m),
        (1 : ℚ) / (2 : ℚ) ^ (2 * zeros y + 1) = (1 : ℚ) / (2 : ℚ) ^ (2 * m + 1) := by
      intro y hy; rw [(Finset.mem_filter.mp hy).2.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Lcount, mul_one_div]
  -- Group second sum by m = zeros y (where zeros y = ones y + 1, so m ≥ 1)
  have hsum2 :
      ∑ y ∈ Lset v, (if zeros y = ones y + 1 then (1 : ℚ) / (2 : ℚ) ^ (2 * ones y + 2) else 0) =
        ∑ m ∈ Finset.Ico 1 M, (Lcount v m (m - 1) : ℚ) / (2 : ℚ) ^ (2 * m) := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := zeros) (t := Finset.Ico 1 M) (fun y hy => by
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_Ico.mpr ⟨by omega, (hM y hy'.1).1⟩)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hfilt : ((Lset v).filter (fun y => zeros y = ones y + 1)).filter (fun y => zeros y = m) =
        (Lset v).filter (fun y => zeros y = m ∧ ones y = m - 1) := by
      ext y; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hy, h1⟩, h2⟩; exact ⟨hy, h2, by omega⟩
      · rintro ⟨hy, h1, h2⟩; exact ⟨⟨hy, by omega⟩, h1⟩
    rw [hfilt]
    have hconst : ∀ y ∈ (Lset v).filter (fun y => zeros y = m ∧ ones y = m - 1),
        (1 : ℚ) / (2 : ℚ) ^ (2 * ones y + 2) = (1 : ℚ) / (2 : ℚ) ^ (2 * m) := by
      intro y hy
      have ho := (Finset.mem_filter.mp hy).2.2
      congr 2; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Lcount, mul_one_div]
  rw [hsum1, hsum2]
  have hMpos : 1 ≤ M := by
    have h0 := hM [] (Finset.mem_union_left _ (nil_mem_D v))
    simp [zeros_nil] at h0
    omega
  have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), Lcount_zero_zero]
  simp only [Nat.cast_one, mul_zero, zero_add, pow_one]
  rw [Finset.sum_sub_distrib]
  ring

theorem phiNeg_C_le_half (v : List Bool) : phiNeg (C v) ≤ 1 / 2 := by
  rw [C_factorization, phiNeg_add, phiNeg_add, phiNeg_one, zero_add]
  let M := v.length + 3
  have hM : ∀ y ∈ Lset v, zeros y < M ∧ ones y < M := by
    intro y hy
    have hlen : y.length ≤ v.length + 1 := by
      simp only [Lset, Finset.mem_union] at hy
      rcases hy with hD | hH
      · exact (mem_D.mp hD).length_le.trans (Nat.le_succ _)
      · rcases mem_bd1.mp (Finset.mem_filter.mp hH).1 with ⟨x, hx, rfl, _⟩
        simp only [List.length_append, List.length_singleton]
        exact Nat.add_le_add_right hx.length_le 1
    have hsum := zeros_add_ones y
    omega
  rw [phiNeg_Λ_mul_J v M hM]
  have hterm_le : ∀ m ∈ Finset.Ico 1 M,
      (Lcount v m m : ℚ) / (2 : ℚ) ^ (2 * m + 1) -
      (Lcount v m (m - 1) : ℚ) / (2 : ℚ) ^ (2 * m) ≤ 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hle : (Lcount v m m : ℚ) ≤ 2 * (Lcount v m (m - 1) : ℚ) := by
      exact_mod_cast Lcount_diag_le v m hm1
    have hpow : (2 : ℚ) ^ (2 * m + 1) = 2 * (2 : ℚ) ^ (2 * m) := by rw [pow_succ]; ring
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * m) := by positivity
    rw [hpow]
    have h1 : (Lcount v m m : ℚ) / (2 * (2 : ℚ) ^ (2 * m)) ≤
        (2 * (Lcount v m (m - 1) : ℚ)) / (2 * (2 : ℚ) ^ (2 * m)) :=
      div_le_div_of_nonneg_right hle (by positivity)
    have h2 : (2 * (Lcount v m (m - 1) : ℚ)) / (2 * (2 : ℚ) ^ (2 * m)) =
        (Lcount v m (m - 1) : ℚ) / (2 : ℚ) ^ (2 * m) := by
      field_simp
    linarith
  by_cases hzo : zeros v ≤ ones v
  · have hs0 : phiNeg (sPoly v) = 0 := by
      rw [sPoly_eq, phiNeg_single]
      have : ¬ (ones v + 1 < zeros v + 1) := by omega
      simp [this]
    rw [hs0, add_zero]
    have hsum_le : ∑ m ∈ Finset.Ico 1 M,
        ((Lcount v m m : ℚ) / (2 : ℚ) ^ (2 * m + 1) -
         (Lcount v m (m - 1) : ℚ) / (2 : ℚ) ^ (2 * m)) ≤ 0 :=
      Finset.sum_nonpos hterm_le
    linarith
  · have hlt : ones v < zeros v := by omega
    let o := ones v
    have ho_mem : o + 1 ∈ Finset.Ico 1 M := by
      rw [Finset.mem_Ico]
      have := zeros_add_ones v
      omega
    have hdiag0 : Lcount v (o + 1) (o + 1) = 0 :=
      Lcount_eq_zero_of_ones_gt v (o + 1) (o + 1) (by omega)
    have hsub1 : 1 ≤ Lcount v (o + 1) o := by
      obtain ⟨u, hu, huz, huo⟩ := exists_sublist_of_counts v (o + 1) o (by omega) le_rfl
      have hu_mem : u ∈ (Lset v).filter (fun y => zeros y = o + 1 ∧ ones y = o) := by
        simp only [Finset.mem_filter, Lset, Finset.mem_union, mem_D]
        exact ⟨Or.inl hu, huz, huo⟩
      exact Finset.card_pos.mpr ⟨u, hu_mem⟩
    have hspecial :
        (Lcount v (o + 1) (o + 1) : ℚ) / (2 : ℚ) ^ (2 * (o + 1) + 1) -
        (Lcount v (o + 1) (o + 1 - 1) : ℚ) / (2 : ℚ) ^ (2 * (o + 1)) ≤
          -(1 / (2 : ℚ) ^ (2 * o + 2)) := by
      rw [hdiag0, Nat.add_sub_cancel]
      simp only [Nat.cast_zero, zero_div, zero_sub]
      have h1 : (1 : ℚ) ≤ (Lcount v (o + 1) o : ℚ) := by exact_mod_cast hsub1
      have hdiv : (1 : ℚ) / (2 : ℚ) ^ (2 * o + 2) ≤
          (Lcount v (o + 1) o : ℚ) / (2 : ℚ) ^ (2 * o + 2) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have he : 2 * (o + 1) = 2 * o + 2 := by omega
      rw [he]
      linarith
    have hsum_le :
        ∑ m ∈ Finset.Ico 1 M,
          ((Lcount v m m : ℚ) / (2 : ℚ) ^ (2 * m + 1) -
           (Lcount v m (m - 1) : ℚ) / (2 : ℚ) ^ (2 * m)) ≤
          -(1 / (2 : ℚ) ^ (2 * o + 2)) := by
      rw [← Finset.add_sum_erase _ _ ho_mem]
      have hrest : ∑ m ∈ (Finset.Ico 1 M).erase (o + 1),
          ((Lcount v m m : ℚ) / (2 : ℚ) ^ (2 * m + 1) -
           (Lcount v m (m - 1) : ℚ) / (2 : ℚ) ^ (2 * m)) ≤ 0 :=
        Finset.sum_nonpos fun m hm => hterm_le m (Finset.mem_of_mem_erase hm)
      linarith
    have hs_le : phiNeg (sPoly v) ≤ 1 / (2 : ℚ) ^ (2 * o + 2) := by
      rw [sPoly_eq, phiNeg_single]
      have hlt' : ones v + 1 < zeros v + 1 := by omega
      simp only [hlt', ↓reduceIte, Int.cast_one]
      have hexp : 2 * o + 2 ≤ zeros v + 1 + (ones v + 1) := by omega
      have hpow : (2 : ℚ) ^ (2 * o + 2) ≤ (2 : ℚ) ^ (zeros v + 1 + (ones v + 1)) :=
        pow_le_pow_right₀ (by norm_num) hexp
      exact one_div_le_one_div_of_le (by positivity) hpow
    linarith

end TuDeng
