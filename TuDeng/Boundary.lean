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

public import Mathlib

@[expose] public section

namespace TuDeng

/-! ### Two-variable polynomials `ℤ[X, Y]` via `AddMonoidAlgebra ℤ (ℕ × ℕ)` -/

abbrev Poly := AddMonoidAlgebra ℤ (ℕ × ℕ)

noncomputable def X : Poly := AddMonoidAlgebra.single (1, 0) 1
noncomputable def Y : Poly := AddMonoidAlgebra.single (0, 1) 1
noncomputable def Λ : Poly := X + Y - 1

def zeros (u : List Bool) : ℕ := u.count false
def ones (u : List Bool) : ℕ := u.count true

lemma zeros_nil : zeros [] = 0 := rfl
lemma ones_nil : ones [] = 0 := rfl

lemma zeros_cons (b : Bool) (u : List Bool) :
    zeros (b :: u) = (if b = false then 1 else 0) + zeros u := by
  cases b <;> simp [zeros, add_comm]

lemma ones_cons (b : Bool) (u : List Bool) :
    ones (b :: u) = (if b = true then 1 else 0) + ones u := by
  cases b <;> simp [ones, add_comm]

lemma zeros_append (u v : List Bool) : zeros (u ++ v) = zeros u + zeros v :=
  List.count_append

lemma ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v :=
  List.count_append

lemma zeros_add_ones (u : List Bool) : zeros u + ones u = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp [zeros_cons, ones_cons] <;> omega

lemma zeros_le_of_sublist {u v : List Bool} (h : List.Sublist u v) : zeros u ≤ zeros v :=
  h.count_le false

lemma ones_le_of_sublist {u v : List Bool} (h : List.Sublist u v) : ones u ≤ ones v :=
  h.count_le true

noncomputable def ω (u : List Bool) : Poly :=
  AddMonoidAlgebra.single (zeros u, ones u) 1

lemma ω_nil : ω [] = 1 := rfl

lemma ω_singleton_false : ω [false] = X := rfl

lemma ω_singleton_true : ω [true] = Y := rfl

lemma ω_append (u v : List Bool) : ω (u ++ v) = ω u * ω v := by
  simp only [ω, zeros_append, ones_append]
  rw [AddMonoidAlgebra.single_mul_single]
  simp [Prod.mk_add_mk]

lemma ω_concat_false (u : List Bool) : ω (u ++ [false]) = X * ω u := by
  rw [ω_append, ω_singleton_false, mul_comm]

lemma ω_concat_true (u : List Bool) : ω (u ++ [true]) = Y * ω u := by
  rw [ω_append, ω_singleton_true, mul_comm]

lemma ω_cons_false (u : List Bool) : ω (false :: u) = X * ω u := by
  have h := ω_append [false] u
  simpa [ω_singleton_false] using h

lemma ω_cons_true (u : List Bool) : ω (true :: u) = Y * ω u := by
  have h := ω_append [true] u
  simpa [ω_singleton_true] using h

/-! ### Strict negative half-plane functional `Φ₋` -/

noncomputable def phiNeg (F : Poly) : ℚ :=
  F.coeff.sum fun p c => if p.2 < p.1 then (c : ℚ) / (2 : ℚ) ^ (p.1 + p.2) else 0

lemma phiNeg_zero : phiNeg 0 = 0 := by
  simp [phiNeg]

lemma phiNeg_single (a b : ℕ) (c : ℤ) :
    phiNeg (AddMonoidAlgebra.single (a, b) c) =
      if b < a then (c : ℚ) / (2 : ℚ) ^ (a + b) else 0 := by
  unfold phiNeg
  simp [Finsupp.sum_single_index]

lemma phiNeg_one : phiNeg 1 = 0 := by
  have h1 : (1 : Poly) = AddMonoidAlgebra.single (0, 0) 1 := rfl
  rw [h1, phiNeg_single]
  simp

lemma phiNeg_add (F G : Poly) : phiNeg (F + G) = phiNeg F + phiNeg G := by
  unfold phiNeg
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro p; split_ifs <;> simp
  · intro p c₁ c₂; split_ifs <;> simp [add_div]

lemma phiNeg_sub (F G : Poly) : phiNeg (F - G) = phiNeg F - phiNeg G := by
  have h := phiNeg_add (F - G) G
  rw [sub_add_cancel] at h
  linarith

lemma phiNeg_smul (c : ℤ) (F : Poly) : phiNeg (c • F) = (c : ℚ) * phiNeg F := by
  unfold phiNeg
  rw [AddMonoidAlgebra.coeff_smul]
  induction F.coeff using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [smul_add, Finsupp.sum_add_index', Finsupp.sum_add_index', hf, hg, mul_add]
    · intro p; split_ifs <;> simp
    · intro p c₁ c₂; split_ifs <;> simp [add_div]
    · intro p; split_ifs <;> simp
    · intro p c₁ c₂; split_ifs <;> simp [add_div]
  | single p d =>
    rw [Finsupp.smul_single, Finsupp.sum_single_index, Finsupp.sum_single_index]
    · split_ifs
      · simp only [smul_eq_mul, Int.cast_mul]; ring
      · simp
    · split_ifs <;> simp
    · split_ifs <;> simp

lemma phiNeg_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) :
    phiNeg (∑ i ∈ s, f i) = ∑ i ∈ s, phiNeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiNeg_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, phiNeg_add, ih]

lemma phiNeg_Λ_mul_single (a b : ℕ) :
    phiNeg (Λ * AddMonoidAlgebra.single (a, b) 1) =
      if a = b then 1 / (2 : ℚ) ^ (2 * a + 1)
      else if a = b + 1 then -(1 / (2 : ℚ) ^ (2 * b + 2))
      else 0 := by
  have hmul : Λ * AddMonoidAlgebra.single (a, b) 1 =
      AddMonoidAlgebra.single (a + 1, b) 1 +
      AddMonoidAlgebra.single (a, b + 1) 1 -
      AddMonoidAlgebra.single (a, b) 1 := by
    simp only [Λ, X, Y, sub_mul, add_mul, one_mul, AddMonoidAlgebra.single_mul_single,
      Prod.mk_add_mk, mul_one]
    congr 1; congr 1
    · congr 1; ext <;> simp [add_comm]
    · congr 1; ext <;> simp [add_comm]
  rw [hmul, phiNeg_sub, phiNeg_add, phiNeg_single, phiNeg_single, phiNeg_single]
  by_cases h1 : a = b
  · subst h1
    simp only [↓reduceIte, lt_add_iff_pos_right, zero_lt_one, not_lt_of_ge (Nat.le_succ a),
      lt_self_iff_false, add_zero, sub_zero]
    have h2 : a + 1 + a = 2 * a + 1 := by omega
    rw [h2]; norm_num
  · by_cases h2 : a = b + 1
    · subst h2
      simp only [h1, ↓reduceIte, lt_self_iff_false, add_zero]
      have hlt1 : b < b + 1 + 1 := by omega
      have hlt2 : b < b + 1 := by omega
      simp only [hlt1, hlt2, ↓reduceIte]
      have he1 : b + 1 + 1 + b = 2 * b + 2 := by omega
      have he2 : b + 1 + b = 2 * b + 1 := by omega
      rw [he1, he2, pow_succ]
      push_cast; ring
    · simp only [h1, h2, ↓reduceIte]
      by_cases hgt : b + 1 < a
      · have hlt1 : b < a + 1 := by omega
        have hlt2 : b < a := by omega
        simp only [hlt1, hgt, hlt2, ↓reduceIte]
        have he : a + 1 + b = a + (b + 1) := by omega
        rw [he, show a + (b + 1) = (a + b) + 1 by omega, pow_succ]
        push_cast; ring
      · have hle : a < b := by omega
        have h1' : ¬ b < a + 1 := by omega
        have h2' : ¬ b + 1 < a := by omega
        have h3' : ¬ b < a := by omega
        simp [h1', h2', h3']

/-! ### Principal subsequence ideal `D(v)` and directional boundaries `bd0(v), bd1(v)` -/

def D (v : List Bool) : Finset (List Bool) := v.sublists.toFinset

lemma mem_D {u v : List Bool} : u ∈ D v ↔ List.Sublist u v := by
  simp [D]

lemma nil_mem_D (v : List Bool) : [] ∈ D v := by
  simp [mem_D]

lemma self_mem_D (v : List Bool) : v ∈ D v := by
  simp [mem_D]

def bd0 (v : List Bool) : Finset (List Bool) :=
  ((D v).image (· ++ [false])).filter (· ∉ D v)

def bd1 (v : List Bool) : Finset (List Bool) :=
  ((D v).image (· ++ [true])).filter (· ∉ D v)

lemma mem_bd0 {w v : List Bool} :
    w ∈ bd0 v ↔ ∃ x, List.Sublist x v ∧ w = x ++ [false] ∧ ¬ List.Sublist w v := by
  simp only [bd0, Finset.mem_filter, Finset.mem_image, mem_D]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hnot⟩; exact ⟨x, hx, rfl, hnot⟩
  · rintro ⟨x, hx, rfl, hnot⟩; exact ⟨⟨x, hx, rfl⟩, hnot⟩

lemma mem_bd1 {w v : List Bool} :
    w ∈ bd1 v ↔ ∃ x, List.Sublist x v ∧ w = x ++ [true] ∧ ¬ List.Sublist w v := by
  simp only [bd1, Finset.mem_filter, Finset.mem_image, mem_D]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hnot⟩; exact ⟨x, hx, rfl, hnot⟩
  · rintro ⟨x, hx, rfl, hnot⟩; exact ⟨⟨x, hx, rfl⟩, hnot⟩

lemma disjoint_D_bd0 (v : List Bool) : Disjoint (D v) (bd0 v) := by
  rw [Finset.disjoint_left]
  intro w hw hbd
  rcases mem_bd0.mp hbd with ⟨_, _, _, hnot⟩
  exact hnot (mem_D.mp hw)

lemma disjoint_D_bd1 (v : List Bool) : Disjoint (D v) (bd1 v) := by
  rw [Finset.disjoint_left]
  intro w hw hbd
  rcases mem_bd1.mp hbd with ⟨_, _, _, hnot⟩
  exact hnot (mem_D.mp hw)

lemma sublist_concat_iff {u v : List Bool} {b : Bool} :
    List.Sublist u (v ++ [b]) ↔ List.Sublist u v ∨ ∃ x, List.Sublist x v ∧ u = x ++ [b] := by
  constructor
  · intro h
    rw [List.sublist_append_iff] at h
    rcases h with ⟨u₁, u₂, rfl, h1, h2⟩
    rcases List.sublist_singleton.mp h2 with rfl | rfl
    · left; simpa using h1
    · right; exact ⟨u₁, h1, rfl⟩
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact h.trans (List.sublist_append_left v [b])
    · exact hx.append (List.Sublist.refl [b])

lemma concat_sublist_concat_iff {x v : List Bool} {b : Bool} :
    List.Sublist (x ++ [b]) (v ++ [b]) ↔ List.Sublist x v := by
  constructor
  · intro h
    have hr := h.reverse
    rw [List.reverse_append, List.reverse_append] at hr
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hr
    have hr' := List.cons_sublist_cons.mp hr
    simpa using hr'.reverse
  · intro h
    exact h.append (List.Sublist.refl [b])

lemma concat_ne_sublist_concat_iff {x v : List Bool} {a b : Bool} (hab : a ≠ b) :
    List.Sublist (x ++ [a]) (v ++ [b]) ↔ List.Sublist (x ++ [a]) v := by
  constructor
  · intro h
    rcases sublist_concat_iff.mp h with h1 | ⟨y, _, hy⟩
    · exact h1
    · have := congrArg List.getLast? hy
      simp [hab] at this
  · intro h
    exact h.trans (List.sublist_append_left v [b])

lemma D_concat_false (v : List Bool) : D (v ++ [false]) = D v ∪ bd0 v := by
  ext w
  simp only [Finset.mem_union, mem_D, mem_bd0]
  rw [sublist_concat_iff]
  by_cases hw : List.Sublist w v
  · simp [hw]
  · simp [hw]

lemma D_concat_true (v : List Bool) : D (v ++ [true]) = D v ∪ bd1 v := by
  ext w
  simp only [Finset.mem_union, mem_D, mem_bd1]
  rw [sublist_concat_iff]
  by_cases hw : List.Sublist w v
  · simp [hw]
  · simp [hw]

lemma bd0_nil : bd0 [] = {[false]} := by
  ext w
  simp only [mem_bd0, Finset.mem_singleton, List.sublist_nil]
  constructor
  · rintro ⟨x, rfl, rfl, _⟩; rfl
  · rintro rfl; exact ⟨[], rfl, rfl, by simp⟩

lemma bd1_nil : bd1 [] = {[true]} := by
  ext w
  simp only [mem_bd1, Finset.mem_singleton, List.sublist_nil]
  constructor
  · rintro ⟨x, rfl, rfl, _⟩; rfl
  · rintro rfl; exact ⟨[], rfl, rfl, by simp⟩

lemma bd0_concat_false (v : List Bool) :
    bd0 (v ++ [false]) = (bd0 v).image (· ++ [false]) := by
  ext w
  simp only [mem_bd0, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl, hnot⟩
    have hxnot : ¬ List.Sublist x v := fun h => hnot (h.append (List.Sublist.refl [false]))
    rcases sublist_concat_iff.mp hx with h | ⟨y, hy, rfl⟩
    · exact (hxnot h).elim
    · exact ⟨y ++ [false], ⟨y, hy, rfl, hxnot⟩, rfl⟩
  · rintro ⟨x, ⟨y, hy, rfl, hynot⟩, rfl⟩
    refine ⟨y ++ [false], hy.append (List.Sublist.refl _), rfl, ?_⟩
    rw [concat_sublist_concat_iff]
    exact hynot

lemma bd1_concat_false (v : List Bool) :
    bd1 (v ++ [false]) = bd1 v ∪ (bd0 v).image (· ++ [true]) := by
  ext w
  simp only [Finset.mem_union, Finset.mem_image, mem_bd1, mem_bd0]
  constructor
  · rintro ⟨x, hx, rfl, hnot⟩
    rw [concat_ne_sublist_concat_iff (by decide : true ≠ false)] at hnot
    by_cases hxv : List.Sublist x v
    · left; exact ⟨x, hxv, rfl, hnot⟩
    · right
      rcases sublist_concat_iff.mp hx with h | ⟨y, hy, rfl⟩
      · exact (hxv h).elim
      · exact ⟨y ++ [false], ⟨y, hy, rfl, hxv⟩, rfl⟩
  · rintro (⟨x, hx, rfl, hnot⟩ | ⟨x, ⟨y, hy, rfl, hynot⟩, rfl⟩)
    · refine ⟨x, hx.trans (List.sublist_append_left v [false]), rfl, ?_⟩
      rw [concat_ne_sublist_concat_iff (by decide : true ≠ false)]
      exact hnot
    · refine ⟨y ++ [false], hy.append (List.Sublist.refl _), rfl, ?_⟩
      rw [concat_ne_sublist_concat_iff (by decide : true ≠ false)]
      intro hsub
      exact hynot ((List.sublist_append_left (y ++ [false]) [true]).trans hsub)

lemma disjoint_bd1_image_bd0 (v : List Bool) :
    Disjoint (bd1 v) ((bd0 v).image (· ++ [true])) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rcases mem_bd1.mp hw1 with ⟨x, hx, rfl, _⟩
  rcases Finset.mem_image.mp hw2 with ⟨y, hy, hyEq⟩
  have hxy : y = x := List.append_inj_left' hyEq rfl
  subst hxy
  rcases mem_bd0.mp hy with ⟨_, _, _, hnot⟩
  exact hnot hx

lemma bd1_concat_true (v : List Bool) :
    bd1 (v ++ [true]) = (bd1 v).image (· ++ [true]) := by
  ext w
  simp only [mem_bd1, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl, hnot⟩
    have hxnot : ¬ List.Sublist x v := fun h => hnot (h.append (List.Sublist.refl [true]))
    rcases sublist_concat_iff.mp hx with h | ⟨y, hy, rfl⟩
    · exact (hxnot h).elim
    · exact ⟨y ++ [true], ⟨y, hy, rfl, hxnot⟩, rfl⟩
  · rintro ⟨x, ⟨y, hy, rfl, hynot⟩, rfl⟩
    refine ⟨y ++ [true], hy.append (List.Sublist.refl _), rfl, ?_⟩
    rw [concat_sublist_concat_iff]
    exact hynot

lemma bd0_concat_true (v : List Bool) :
    bd0 (v ++ [true]) = bd0 v ∪ (bd1 v).image (· ++ [false]) := by
  ext w
  simp only [Finset.mem_union, Finset.mem_image, mem_bd0, mem_bd1]
  constructor
  · rintro ⟨x, hx, rfl, hnot⟩
    rw [concat_ne_sublist_concat_iff (by decide : false ≠ true)] at hnot
    by_cases hxv : List.Sublist x v
    · left; exact ⟨x, hxv, rfl, hnot⟩
    · right
      rcases sublist_concat_iff.mp hx with h | ⟨y, hy, rfl⟩
      · exact (hxv h).elim
      · exact ⟨y ++ [true], ⟨y, hy, rfl, hxv⟩, rfl⟩
  · rintro (⟨x, hx, rfl, hnot⟩ | ⟨x, ⟨y, hy, rfl, hynot⟩, rfl⟩)
    · refine ⟨x, hx.trans (List.sublist_append_left v [true]), rfl, ?_⟩
      rw [concat_ne_sublist_concat_iff (by decide : false ≠ true)]
      exact hnot
    · refine ⟨y ++ [true], hy.append (List.Sublist.refl _), rfl, ?_⟩
      rw [concat_ne_sublist_concat_iff (by decide : false ≠ true)]
      intro hsub
      exact hynot ((List.sublist_append_left (y ++ [true]) [false]).trans hsub)

lemma disjoint_bd0_image_bd1 (v : List Bool) :
    Disjoint (bd0 v) ((bd1 v).image (· ++ [false])) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rcases mem_bd0.mp hw1 with ⟨x, hx, rfl, _⟩
  rcases Finset.mem_image.mp hw2 with ⟨y, hy, hyEq⟩
  have hxy : y = x := List.append_inj_left' hyEq rfl
  subst hxy
  rcases mem_bd1.mp hy with ⟨_, _, _, hnot⟩
  exact hnot hx

/-! ### Enumerators `I v, B0 v, B1 v, C v` and Lemmas 2.1, 2.2, 4.1, 4.2 -/

noncomputable def I (v : List Bool) : Poly := ∑ u ∈ D v, ω u
noncomputable def B0 (v : List Bool) : Poly := ∑ u ∈ bd0 v, ω u
noncomputable def B1 (v : List Bool) : Poly := ∑ u ∈ bd1 v, ω u
noncomputable def C (v : List Bool) : Poly := B1 (false :: v) + B0 v

lemma B0_nil : B0 [] = X := by simp [B0, bd0_nil, ω_singleton_false]
lemma B1_nil : B1 [] = Y := by simp [B1, bd1_nil, ω_singleton_true]
lemma I_nil : I [] = 1 := by
  have hD : D [] = {[]} := by ext w; simp [mem_D]
  simp [I, hD, ω_nil]

lemma sum_ω_image_concat_false (S : Finset (List Bool)) :
    ∑ w ∈ S.image (· ++ [false]), ω w = X * ∑ u ∈ S, ω u := by
  rw [Finset.sum_image (fun a _ b _ h => List.append_inj_left' h rfl)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => ω_concat_false u

lemma sum_ω_image_concat_true (S : Finset (List Bool)) :
    ∑ w ∈ S.image (· ++ [true]), ω w = Y * ∑ u ∈ S, ω u := by
  rw [Finset.sum_image (fun a _ b _ h => List.append_inj_left' h rfl)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => ω_concat_true u

/-- Lemma 2.1 (recurrence for `B0`, `B1`). -/
lemma B0_concat_false (v : List Bool) : B0 (v ++ [false]) = X * B0 v := by
  simp only [B0, bd0_concat_false, sum_ω_image_concat_false]

lemma B1_concat_false (v : List Bool) : B1 (v ++ [false]) = Y * B0 v + B1 v := by
  simp only [B1, bd1_concat_false, Finset.sum_union (disjoint_bd1_image_bd0 v),
    sum_ω_image_concat_true, B0, add_comm]

lemma B0_concat_true (v : List Bool) : B0 (v ++ [true]) = B0 v + X * B1 v := by
  simp only [B0, bd0_concat_true, Finset.sum_union (disjoint_bd0_image_bd1 v),
    sum_ω_image_concat_false, B1]

lemma B1_concat_true (v : List Bool) : B1 (v ++ [true]) = Y * B1 v := by
  simp only [B1, bd1_concat_true, sum_ω_image_concat_true]

lemma I_concat_false (v : List Bool) : I (v ++ [false]) = I v + B0 v := by
  simp only [I, B0, D_concat_false, Finset.sum_union (disjoint_D_bd0 v)]

lemma I_concat_true (v : List Bool) : I (v ++ [true]) = I v + B1 v := by
  simp only [I, B1, D_concat_true, Finset.sum_union (disjoint_D_bd1 v)]

/-- Lemma 2.2: `B0 v + B1 v = 1 + Λ * I v`. -/
lemma B0_add_B1 (v : List Bool) : B0 v + B1 v = 1 + Λ * I v := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [B0_nil, B1_nil, I_nil, Λ]
    ring
  | append_singleton v b ih =>
    cases b
    · rw [B0_concat_false, B1_concat_false, I_concat_false]
      have h : X * B0 v + (Y * B0 v + B1 v) = (B0 v + B1 v) + Λ * B0 v := by
        simp only [Λ]; ring
      rw [h, ih]; ring
    · rw [B0_concat_true, B1_concat_true, I_concat_true]
      have h : (B0 v + X * B1 v) + Y * B1 v = (B0 v + B1 v) + Λ * B1 v := by
        simp only [Λ]; ring
      rw [h, ih]; ring

/-! ### Lemma 4.1 & Corollary 4.2: Cross-boundary factorization -/

noncomputable def dPoly (v : List Bool) : Poly := X * ω v
noncomputable def sPoly (v : List Bool) : Poly := Y * dPoly v

lemma dPoly_nil : dPoly [] = X := by simp [dPoly, ω_nil]
lemma dPoly_concat_false (v : List Bool) : dPoly (v ++ [false]) = X * dPoly v := by
  simp only [dPoly, ω_concat_false]
lemma dPoly_concat_true (v : List Bool) : dPoly (v ++ [true]) = Y * dPoly v := by
  simp only [dPoly, ω_concat_true]; ring
lemma sPoly_eq (v : List Bool) :
    sPoly v = AddMonoidAlgebra.single (zeros v + 1, ones v + 1) 1 := by
  simp only [sPoly, dPoly, X, Y, ω, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]
  congr 1; ext <;> simp [add_comm]

noncomputable def stepUH (acc : Poly × Poly × Poly) (b : Bool) : Poly × Poly × Poly :=
  match b with
  | false => (X * acc.1, acc.2.1 + Y * acc.1, X * acc.2.2)
  | true => (acc.1 + X * acc.2.1 + acc.2.2, Y * acc.2.1, Y * acc.2.2)

noncomputable def UHd (v : List Bool) : Poly × Poly × Poly :=
  v.foldl stepUH (0, 0, X)

lemma UHd_nil : UHd [] = (0, 0, X) := rfl

lemma UHd_concat (v : List Bool) (b : Bool) : UHd (v ++ [b]) = stepUH (UHd v) b := by
  simp [UHd, List.foldl_append]

lemma UHd_d (v : List Bool) : (UHd v).2.2 = dPoly v := by
  induction v using List.reverseRecOn with
  | nil => simp [UHd_nil, dPoly_nil]
  | append_singleton v b ih =>
    rw [UHd_concat]
    cases b <;> simp [stepUH, ih, dPoly_concat_false, dPoly_concat_true]

noncomputable def U' (v : List Bool) : Poly := (UHd v).1
noncomputable def H' (v : List Bool) : Poly := (UHd v).2.1

lemma U'_nil : U' [] = 0 := rfl
lemma H'_nil : H' [] = 0 := rfl

lemma U'_concat_false (v : List Bool) : U' (v ++ [false]) = X * U' v := by
  simp [U', UHd_concat, stepUH]

lemma H'_concat_false (v : List Bool) : H' (v ++ [false]) = H' v + Y * U' v := by
  simp [H', U', UHd_concat, stepUH]

lemma U'_concat_true (v : List Bool) : U' (v ++ [true]) = U' v + X * H' v + dPoly v := by
  simp [U', H', UHd_concat, stepUH, UHd_d]

lemma H'_concat_true (v : List Bool) : H' (v ++ [true]) = Y * H' v := by
  simp [H', UHd_concat, stepUH]

/-- Lemma 4.1: `B0 (false :: v) - B0 v` and `B1 (false :: v) - B1 v`. -/
lemma B_diff_cons_false (v : List Bool) :
    B0 (false :: v) - B0 v = -sPoly v + Λ * (U' v + dPoly v) ∧
    B1 (false :: v) - B1 v = sPoly v + Λ * H' v := by
  induction v using List.reverseRecOn with
  | nil =>
    have h0 : [false] = [] ++ [false] := rfl
    rw [h0, B0_concat_false, B1_concat_false, B0_nil, B1_nil, U'_nil, H'_nil, dPoly_nil]
    simp only [sPoly, dPoly_nil, Λ]
    constructor <;> ring
  | append_singleton v b ih =>
    obtain ⟨ih0, ih1⟩ := ih
    cases b
    · have hcons : false :: (v ++ [false]) = (false :: v) ++ [false] := rfl
      rw [hcons, B0_concat_false, B0_concat_false, B1_concat_false, B1_concat_false,
        U'_concat_false, H'_concat_false, sPoly, dPoly_concat_false]
      have h0 : X * B0 (false :: v) - X * B0 v = X * (B0 (false :: v) - B0 v) := by ring
      have h1 : (Y * B0 (false :: v) + B1 (false :: v)) - (Y * B0 v + B1 v) =
          Y * (B0 (false :: v) - B0 v) + (B1 (false :: v) - B1 v) := by ring
      rw [h0, h1, ih0, ih1]
      simp only [sPoly, Λ]
      constructor <;> ring
    · have hcons : false :: (v ++ [true]) = (false :: v) ++ [true] := rfl
      rw [hcons, B0_concat_true, B0_concat_true, B1_concat_true, B1_concat_true,
        U'_concat_true, H'_concat_true, sPoly, dPoly_concat_true]
      have h0 : (B0 (false :: v) + X * B1 (false :: v)) - (B0 v + X * B1 v) =
          (B0 (false :: v) - B0 v) + X * (B1 (false :: v) - B1 v) := by ring
      have h1 : Y * B1 (false :: v) - Y * B1 v = Y * (B1 (false :: v) - B1 v) := by ring
      rw [h0, h1, ih0, ih1]
      simp only [sPoly, Λ]
      constructor <;> ring

/-- Corollary 4.2: `C v = 1 + Λ * (I v + H' v) + sPoly v`. -/
lemma C_factorization (v : List Bool) : C v = 1 + Λ * (I v + H' v) + sPoly v := by
  have h1 := (B_diff_cons_false v).2
  have h2 := B0_add_B1 v
  have hB1 : B1 (false :: v) = B1 v + sPoly v + Λ * H' v := by
    calc B1 (false :: v) = (B1 (false :: v) - B1 v) + B1 v := by ring
      _ = (sPoly v + Λ * H' v) + B1 v := by rw [h1]
      _ = B1 v + sPoly v + Λ * H' v := by ring
  calc C v = B1 (false :: v) + B0 v := rfl
    _ = (B1 v + sPoly v + Λ * H' v) + B0 v := by rw [hB1]
    _ = (B0 v + B1 v) + Λ * H' v + sPoly v := by ring
    _ = (1 + Λ * I v) + Λ * H' v + sPoly v := by rw [h2]
    _ = 1 + Λ * (I v + H' v) + sPoly v := by ring

end TuDeng
