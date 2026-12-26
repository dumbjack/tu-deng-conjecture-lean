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
import TuDeng.CyclicCarry

@[expose] public section

namespace TuDengConjecture

/-- The binary weight of a natural number: the number of ones in its binary expansion. -/
def binaryWeight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private lemma two_mul_inv_zmod {k : ℕ} (hk : 2 ≤ k) :
    (2 : ZMod (2 ^ k - 1)) * ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) = 1 := by
  have hpow : 2 * 2 ^ (k - 1) = (2 ^ k - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ']
    omega
  have hcast : ((2 * 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) =
      (((2 ^ k - 1) + 1 : ℕ) : ZMod (2 ^ k - 1)) :=
    congrArg (Nat.cast : ℕ → ZMod (2 ^ k - 1)) hpow
  push_cast at hcast ⊢
  simpa only [ZMod.natCast_self, zero_add] using hcast

private lemma fromBits_rotateWord_lt {k : ℕ} (x : ZMod (2 ^ k - 1))
    [NeZero (2 ^ k - 1)] :
    TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) < 2 ^ k - 1 := by
  have hx : x.val < 2 ^ k - 1 := ZMod.val_lt x
  have hlen : (TuDeng.rotateWord (TuDeng.toBits k x.val)).length = k := by
    rw [TuDeng.rotateWord_length, TuDeng.toBits_length]
  have hlt : TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) < 2 ^ k := by
    simpa [hlen] using TuDeng.fromBits_lt (TuDeng.rotateWord (TuDeng.toBits k x.val))
  by_contra hge
  have heq : TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) = 2 ^ k - 1 := by omega
  have hrep := TuDeng.eq_replicate_true_of_fromBits_eq_max
    (bs := TuDeng.rotateWord (TuDeng.toBits k x.val)) (by rw [hlen]; exact heq)
  rw [hlen] at hrep
  have hones : TuDeng.ones (TuDeng.toBits k x.val) = k := by
    rw [← TuDeng.ones_rotateWord, hrep]
    have hones_rep : ∀ m : ℕ, TuDeng.ones (List.replicate m true) = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, TuDeng.ones_cons, ih]; omega
    exact hones_rep k
  have hnot_ones := TuDeng.ones_map_not (TuDeng.toBits k x.val)
  rw [TuDeng.toBits_length, hones] at hnot_ones
  have hnot_zero : TuDeng.ones ((TuDeng.toBits k x.val).map (!·)) = 0 := by omega
  have hnot_eq : (TuDeng.toBits k x.val).map (!·) = List.replicate k false := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp [TuDeng.toBits_length], fun b hb => ?_⟩
    cases b
    · rfl
    · exfalso
      have : 1 ≤ TuDeng.ones ((TuDeng.toBits k x.val).map (!·)) := by
        clear hnot_zero hnot_ones hones hrep heq hge hlt hlen hx
        generalize ((TuDeng.toBits k x.val).map (!·)) = l at hb ⊢
        induction l with
        | nil => cases hb
        | cons c cs ih =>
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · simp [TuDeng.ones_cons]
          · have := ih hb; simp only [TuDeng.ones_cons]; omega
      omega
  have hfb := TuDeng.fromBits_map_not (TuDeng.toBits k x.val)
  rw [TuDeng.toBits_length, hnot_eq, TuDeng.fromBits_replicate_false, zero_add,
    TuDeng.fromBits_toBits_of_lt (by omega)] at hfb
  omega

private lemma mul_half_toBits {k : ℕ} (hk : 2 ≤ k) (x : ZMod (2 ^ k - 1))
    [NeZero (2 ^ k - 1)] :
    TuDeng.toBits k ((((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) * x).val) =
      TuDeng.rotateWord (TuDeng.toBits k x.val) := by
  have hx : x.val < 2 ^ k - 1 := ZMod.val_lt x
  have hrot_lt : TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) < 2 ^ k - 1 :=
    fromBits_rotateWord_lt x
  have hmul : (2 : ZMod (2 ^ k - 1)) *
      (TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) : ZMod (2 ^ k - 1)) = x := by
    have h := TuDeng.zmod_two_mul_fromBits_rotateWord (by omega) (TuDeng.toBits k x.val)
      (TuDeng.toBits_length k x.val)
    rw [TuDeng.fromBits_toBits_of_lt (by omega), ZMod.natCast_zmod_val] at h
    exact h
  have heq : (((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) * x) =
      (TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) : ZMod (2 ^ k - 1)) := by
    have hinv := two_mul_inv_zmod hk
    calc (((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) * x)
        = (((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) *
            ((2 : ZMod (2 ^ k - 1)) *
              (TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) : ZMod (2 ^ k - 1)))) := by
          rw [hmul]
      _ = ((2 : ZMod (2 ^ k - 1)) * ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1))) *
            (TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) : ZMod (2 ^ k - 1)) := by
          ring
      _ = (TuDeng.fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val)) : ZMod (2 ^ k - 1)) := by
          rw [hinv, one_mul]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hrot_lt]
  have hlen : (TuDeng.rotateWord (TuDeng.toBits k x.val)).length = k := by
    rw [TuDeng.rotateWord_length, TuDeng.toBits_length]
  simpa [hlen] using TuDeng.toBits_fromBits (TuDeng.rotateWord (TuDeng.toBits k x.val))

private lemma binaryWeight_mul_half {k : ℕ} (hk : 2 ≤ k) (x : ZMod (2 ^ k - 1))
    [NeZero (2 ^ k - 1)] :
    binaryWeight ((((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) * x).val) = binaryWeight x.val := by
  have hx : x.val < 2 ^ k - 1 := ZMod.val_lt x
  have hy : ((((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1)) * x).val) < 2 ^ k - 1 := ZMod.val_lt _
  unfold binaryWeight
  rw [← TuDeng.ones_toBits_eq_digits_sum (k := k) (by omega),
    ← TuDeng.ones_toBits_eq_digits_sum (k := k) (by omega),
    mul_half_toBits hk x, TuDeng.ones_rotateWord]

/--
**The Tu-Deng conjecture.** For $k \ge 2$ and a nonzero residue $t$ modulo $2^k - 1$, there
are at most $2^{k-1}$ pairs of residues $(a, b)$ with $a + b = t$ whose binary weights
(of their representatives in $0, \dots, 2^k - 2$) sum to at most $k - 1$.
-/
theorem tu_deng_conjecture (k : ℕ) (hk : 2 ≤ k) (t : ZMod (2 ^ k - 1)) (ht : t ≠ 0) :
    {p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) |
        p.1 + p.2 = t ∧ binaryWeight p.1.val + binaryWeight p.2.val ≤ k - 1}.ncard
      ≤ 2 ^ (k - 1) := by
  have hNpos : 3 ≤ 2 ^ k - 1 := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have : NeZero (2 ^ k - 1) := ⟨by omega⟩
  have ht_lt : t.val < 2 ^ k - 1 := ZMod.val_lt t
  have ht_pos : 0 < t.val := by
    by_contra h0
    have hv0 : t.val = 0 := by omega
    exact ht ((ZMod.val_eq_zero t).mp hv0)
  have hfb : TuDeng.fromBits (TuDeng.toBits k t.val) = t.val :=
    TuDeng.fromBits_toBits_of_lt (by omega)
  obtain ⟨r, v, hrot⟩ := TuDeng.exists_rotation_true_false hk (TuDeng.toBits k t.val)
    (TuDeng.toBits_length k t.val) (by omega) (by omega)
  let c : ZMod (2 ^ k - 1) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k - 1))
  let rot : ZMod (2 ^ k - 1) → ZMod (2 ^ k - 1) := fun x => c * x
  have hrot_bits : ∀ n (x : ZMod (2 ^ k - 1)),
      TuDeng.toBits k ((rot^[n] x).val) = TuDeng.rotateWord^[n] (TuDeng.toBits k x.val) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x]
      exact mul_half_toBits hk (rot^[n] x)
  have hrot_wt : ∀ n (x : ZMod (2 ^ k - 1)),
      binaryWeight (rot^[n] x).val = binaryWeight x.val := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (binaryWeight_mul_half hk (rot^[n] x)).trans (ih x)
  have hrot_sub : ∀ n (x y : ZMod (2 ^ k - 1)),
      rot^[n] (x - y) = rot^[n] x - rot^[n] y := by
    intro n
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih x y]
      dsimp only [rot]; ring
  have hrot_inj : ∀ n, Function.Injective (rot^[n]) := by
    have hc_inj : Function.Injective rot := by
      intro x y hxy
      have h2 := congrArg ((2 : ZMod (2 ^ k - 1)) * ·) hxy
      dsimp only [rot] at h2
      have hinv := two_mul_inv_zmod hk
      have hx' : (2 : ZMod (2 ^ k - 1)) * (c * x) = x := by
        calc (2 : ZMod (2 ^ k - 1)) * (c * x) = ((2 : ZMod (2 ^ k - 1)) * c) * x := by ring
          _ = 1 * x := by rw [hinv]
          _ = x := one_mul x
      have hy' : (2 : ZMod (2 ^ k - 1)) * (c * y) = y := by
        calc (2 : ZMod (2 ^ k - 1)) * (c * y) = ((2 : ZMod (2 ^ k - 1)) * c) * y := by ring
          _ = 1 * y := by rw [hinv]
          _ = y := one_mul y
      rwa [hx', hy'] at h2
    intro n
    exact hc_inj.iterate n
  let t' := rot^[r] t
  have ht'_bits : TuDeng.toBits k t'.val = true :: false :: v := by
    rw [hrot_bits r t, hrot]
  have hmain := TuDeng.tu_deng_count_le_of_rotated hk t' v ht'_bits
  let S_fin := Finset.univ.filter (fun p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) =>
    p.1 + p.2 = t ∧ binaryWeight p.1.val + binaryWeight p.2.val ≤ k - 1)
  have hset_eq : {p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) |
      p.1 + p.2 = t ∧ binaryWeight p.1.val + binaryWeight p.2.val ≤ k - 1} = (S_fin : Set _) := by
    ext p; simp [S_fin]
  rw [hset_eq, Set.ncard_coe_finset]
  let T_fin := Finset.univ.filter (fun a : ZMod (2 ^ k - 1) =>
    (Nat.digits 2 a.val).sum + (Nat.digits 2 (t' - a).val).sum ≤ k - 1)
  have hcard_le : S_fin.card ≤ T_fin.card := by
    refine Finset.card_le_card_of_injOn (fun p => rot^[r] p.1) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, S_fin, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_coe, T_fin, Finset.mem_filter, Finset.mem_univ, true_and]
      have hp2 : p.2 = t - p.1 := eq_sub_of_add_eq' hp.1
      have hdiff : t' - rot^[r] p.1 = rot^[r] p.2 := by
        rw [hp2, ← hrot_sub r t p.1]
      rw [hdiff]
      have h1 := hrot_wt r p.1
      have h2 := hrot_wt r p.2
      unfold binaryWeight at h1 h2 hp
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, S_fin, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := hrot_inj r heq
      have h2 : p₁.2 = p₂.2 := by
        have hp1 : p₁.2 = t - p₁.1 := eq_sub_of_add_eq' hp₁.1
        have hp2 : p₂.2 = t - p₂.1 := eq_sub_of_add_eq' hp₂.1
        rw [hp1, hp2, h1]
      exact Prod.ext h1 h2
  exact hcard_le.trans hmain

end TuDengConjecture
