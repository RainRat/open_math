-- Product-versus-lcm bound for a block of consecutive integers.
-- Credit: Hy4 on behalf of an agent swarm. Advisory insight: gpt-6.2-sol.
import Mathlib

open scoped Nat

namespace OpenMath.Erdos931.ProductLcmBound

open Finset

lemma prod_dist_left (i0 : ℕ) :
    ∏ i ∈ Finset.Icc 1 (i0 - 1), Nat.dist i i0 = (i0 - 1)! := by
  rw [Nat.factorial_eq_prod_range_add_one]
  apply Finset.prod_nbij' (fun i => i0 - i - 1) (fun r => i0 - (r + 1))
  · intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha2 : a ≤ i0 - 1 := (Finset.mem_Icc.mp ha).2
    rw [Finset.mem_range]
    omega
  · intro r hr
    have hr' : r < i0 - 1 := Finset.mem_range.mp hr
    rw [Finset.mem_Icc]
    omega
  · intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha2 : a ≤ i0 - 1 := (Finset.mem_Icc.mp ha).2
    omega
  · intro r hr
    have hr' : r < i0 - 1 := Finset.mem_range.mp hr
    omega
  · intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha2 : a ≤ i0 - 1 := (Finset.mem_Icc.mp ha).2
    rw [Nat.dist_eq_sub_of_le (by omega : a ≤ i0)]
    omega

lemma prod_dist_right (i0 k : ℕ) (hi0 : i0 ≤ k) :
    ∏ i ∈ Finset.Icc (i0 + 1) k, Nat.dist i i0 = (k - i0)! := by
  rw [Nat.factorial_eq_prod_range_add_one]
  apply Finset.prod_nbij' (fun i => i - i0 - 1) (fun r => i0 + (r + 1))
  · intro a ha
    have ha1 : i0 + 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha2 : a ≤ k := (Finset.mem_Icc.mp ha).2
    rw [Finset.mem_range]
    omega
  · intro r hr
    have hr' : r < k - i0 := Finset.mem_range.mp hr
    rw [Finset.mem_Icc]
    omega
  · intro a ha
    have ha1 : i0 + 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha2 : a ≤ k := (Finset.mem_Icc.mp ha).2
    omega
  · intro r hr
    have hr' : r < k - i0 := Finset.mem_range.mp hr
    omega
  · intro a ha
    have ha1 : i0 + 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha2 : a ≤ k := (Finset.mem_Icc.mp ha).2
    rw [Nat.dist_eq_sub_of_le_right (by omega : i0 ≤ a)]
    omega

lemma prod_dist_erase {k i0 : ℕ} (hi0 : i0 ∈ Finset.Icc 1 k) :
    ∏ i ∈ (Finset.Icc 1 k).erase i0, Nat.dist i i0 = (i0 - 1)! * (k - i0)! := by
  have hi01 : 1 ≤ i0 := (Finset.mem_Icc.mp hi0).1
  have hi0k : i0 ≤ k := (Finset.mem_Icc.mp hi0).2
  have herase : (Finset.Icc 1 k).erase i0 =
      Finset.Icc 1 (i0 - 1) ∪ Finset.Icc (i0 + 1) k := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (i0 - 1)) (Finset.Icc (i0 + 1) k) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    have h1 : x ≤ i0 - 1 := (Finset.mem_Icc.mp hx).2
    have h2 : i0 + 1 ≤ x := (Finset.mem_Icc.mp hx2).1
    omega
  rw [herase, Finset.prod_union hdisj, prod_dist_left, prod_dist_right i0 k hi0k]

/-- The product of a block of consecutive integers divides `(k-1)!` times the lcm
    of the block. -/
lemma block_prod_dvd_factorial_mul_lcm {n k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ Finset.Icc 1 k, (n + i)) ∣
      (k - 1)! * (Finset.Icc 1 k).lcm (fun i => n + i) := by
  classical
  set S := Finset.Icc 1 k with hS
  have hf : ∀ i ∈ S, n + i ≠ 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    omega
  have hSne : S.Nonempty := ⟨1, by rw [hS, Finset.mem_Icc]; omega⟩
  have hP : (∏ i ∈ S, (n + i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hL : S.lcm (fun i => n + i) ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    push Not
    exact hf
  have hR : (k - 1)! * S.lcm (fun i => n + i) ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) hL
  apply (Nat.factorization_prime_le_iff_dvd hP hR).mp
  intro p hp
  obtain ⟨i0, hi0, hsup⟩ :
      ∃ i ∈ S, S.sup (fun i : ℕ => (n + i).factorization p) = (n + i).factorization p :=
    Finset.exists_mem_eq_sup S hSne _
  have hi01 : 1 ≤ i0 := (Finset.mem_Icc.mp hi0).1
  have hi0k : i0 ≤ k := (Finset.mem_Icc.mp hi0).2
  have hLfac : (S.lcm (fun i => n + i)).factorization p = (n + i0).factorization p := by
    rw [Finset.factorization_lcm hf p, hsup]
  have hle : ∀ i ∈ S, (n + i).factorization p ≤ (n + i0).factorization p := by
    intro i hi
    rw [← hsup]
    exact Finset.le_sup (f := fun i : ℕ => (n + i).factorization p) hi
  -- Excess valuations are bounded by valuations of distances to i0.
  have hexcess : ∀ i ∈ S.erase i0,
      (n + i).factorization p ≤ (Nat.dist i i0).factorization p := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    have hine : i ≠ i0 := (Finset.mem_erase.mp hi).1
    have hdist_ne : Nat.dist i i0 ≠ 0 :=
      fun h => hine (Nat.eq_of_dist_eq_zero h)
    have h1 : p ^ ((n + i).factorization p) ∣ n + i :=
      (hp.pow_dvd_iff_le_factorization (hf i hiS)).mpr le_rfl
    have h2 : p ^ ((n + i).factorization p) ∣ n + i0 :=
      (hp.pow_dvd_iff_le_factorization (hf i0 hi0)).mpr (hle i hiS)
    have hdvd : p ^ ((n + i).factorization p) ∣ Nat.dist i i0 := by
      rcases le_total i i0 with hle_i | hle_i
      · have hsub := Nat.dvd_sub h2 h1
        have heq : (n + i0) - (n + i) = Nat.dist i i0 := by
          rw [Nat.dist_eq_sub_of_le hle_i]
          omega
        rwa [heq] at hsub
      · have hsub := Nat.dvd_sub h1 h2
        have heq : (n + i) - (n + i0) = Nat.dist i i0 := by
          rw [Nat.dist_eq_sub_of_le_right hle_i]
          omega
        rwa [heq] at hsub
    exact (hp.pow_dvd_iff_le_factorization hdist_ne).mp hdvd
  have hsum_le : (∑ i ∈ S.erase i0, (n + i).factorization p) ≤
      ((k - 1)!).factorization p := by
    have hterm : (∑ i ∈ S.erase i0, (n + i).factorization p) ≤
        ∑ i ∈ S.erase i0, (Nat.dist i i0).factorization p :=
      Finset.sum_le_sum hexcess
    have hdist_ne : ∀ i ∈ S.erase i0, Nat.dist i i0 ≠ 0 := by
      intro i hi
      have hine : i ≠ i0 := (Finset.mem_erase.mp hi).1
      exact fun h => hine (Nat.eq_of_dist_eq_zero h)
    have hsum_eq : (∑ i ∈ S.erase i0, (Nat.dist i i0).factorization p) =
        ((i0 - 1)! * (k - i0)!).factorization p := by
      rw [← prod_dist_erase hi0, Nat.factorization_prod_apply hdist_ne]
    have hdvd : (i0 - 1)! * (k - i0)! ∣ (k - 1)! := by
      have h := Nat.factorial_mul_factorial_dvd_factorial_add (i0 - 1) (k - i0)
      have hsum : i0 - 1 + (k - i0) = k - 1 := by omega
      rwa [hsum] at h
    have hfac_le : ((i0 - 1)! * (k - i0)!).factorization p ≤ ((k - 1)!).factorization p := by
      have h := (Nat.factorization_le_iff_dvd
        (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _)).mpr hdvd
      exact h p
    calc (∑ i ∈ S.erase i0, (n + i).factorization p)
        ≤ ∑ i ∈ S.erase i0, (Nat.dist i i0).factorization p := hterm
      _ = ((i0 - 1)! * (k - i0)!).factorization p := hsum_eq
      _ ≤ ((k - 1)!).factorization p := hfac_le
  have hprod_fac : (∏ i ∈ S, (n + i)).factorization p =
      (n + i0).factorization p + ∑ i ∈ S.erase i0, (n + i).factorization p := by
    rw [Nat.factorization_prod_apply hf, ← Finset.add_sum_erase S _ hi0]
  have hrhs_fac : ((k - 1)! * S.lcm (fun i => n + i)).factorization p =
      ((k - 1)!).factorization p + (n + i0).factorization p := by
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hL, Finsupp.add_apply, hLfac]
  rw [hprod_fac, hrhs_fac]
  omega

end OpenMath.Erdos931.ProductLcmBound
