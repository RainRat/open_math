-- Reusable support bounds for Erdős 931, adapted from prior partial work.
-- Credit: Hy4 on behalf of an agent swarm.
import Mathlib

namespace OpenMath.Erdos931.SupportBounds

open Finset

abbrev P (n k : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)

/-- Every prime factor of a product of consecutive integers n+1..n+k is at most n+k. -/
lemma primeFactor_le (n k p : ℕ) (hp : p ∈ (P n k).primeFactors) : p ≤ n + k := by
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ P n k := Nat.dvd_of_mem_primeFactors hp
  rw [P] at hpdvd
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff (g := fun i => n + i) hpp.prime).mp hpdvd
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  have hpos : 0 < n + i := by omega
  exact (Nat.le_of_dvd hpos hpi).trans (by omega)

/-- Under equal prime factors and a forward shift, every term n₂+j of the second block
    is composite. -/
lemma not_prime_right (k₁ k₂ n₁ n₂ : ℕ) (hn : n₁ + k₁ ≤ n₂)
    (hEq : (P n₁ k₁).primeFactors = (P n₂ k₂).primeFactors)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 k₂) : ¬ Nat.Prime (n₂ + j) := by
  intro hp
  have hP2ne : P n₂ k₂ ≠ 0 := by
    rw [P, Finset.prod_ne_zero_iff]
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    omega
  have hdvd : n₂ + j ∣ P n₂ k₂ := by
    rw [P]
    exact Finset.dvd_prod_of_mem (fun i => n₂ + i) hj
  have hmem2 : n₂ + j ∈ (P n₂ k₂).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp, hdvd, hP2ne⟩
  have hmem1 : n₂ + j ∈ (P n₁ k₁).primeFactors := by
    simpa [hEq] using hmem2
  have hle : n₂ + j ≤ n₁ + k₁ := primeFactor_le n₁ k₁ (n₂ + j) hmem1
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  omega

/-- Under equal prime factors, every prime dividing a term of the second block is at most n₁+k₁. -/
lemma primeFactor_right_le (k₁ k₂ n₁ n₂ : ℕ) (hn : n₁ + k₁ ≤ n₂)
    (hEq : (P n₁ k₁).primeFactors = (P n₂ k₂).primeFactors)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 k₂) {p : ℕ} (hp : Nat.Prime p) (hpd : p ∣ n₂ + j) :
    p ≤ n₁ + k₁ := by
  have hP2ne : P n₂ k₂ ≠ 0 := by
    rw [P, Finset.prod_ne_zero_iff]
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    omega
  have hdvdP2 : p ∣ P n₂ k₂ := by
    rw [P]
    exact dvd_trans hpd (Finset.dvd_prod_of_mem (fun i => n₂ + i) hj)
  have hmem2 : p ∈ (P n₂ k₂).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp, hdvdP2, hP2ne⟩
  have hmem1 : p ∈ (P n₁ k₁).primeFactors := by
    simpa [hEq] using hmem2
  exact primeFactor_le n₁ k₁ p hmem1

/-- A shared large prime bounds the gap between the two blocks. -/
lemma large_prime_le_gap {p k₁ k₂ n₁ n₂ i j : ℕ}
    (h₃ : n₁ + k₁ ≤ n₂) (hi : i ∈ Finset.Icc 1 k₁) (hj : j ∈ Finset.Icc 1 k₂)
    (hpi : p ∣ n₁ + i) (hpj : p ∣ n₂ + j) :
    p ≤ n₂ - n₁ + k₂ - 1 := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hp_pos : 0 < p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst p
    simp at hpi
    omega
  obtain ⟨a, ha⟩ := hpi
  obtain ⟨b, hb⟩ := hpj
  have hi2 : i ≤ k₁ := (Finset.mem_Icc.mp hi).2
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ k₂ := (Finset.mem_Icc.mp hj).2
  have hle_term : n₁ + i ≤ n₂ + j := by omega
  have hle_ab : a ≤ b := by
    by_contra h
    have hba : b < a := by omega
    have hmul : p * b < p * a := Nat.mul_lt_mul_of_pos_left hba hp_pos
    rw [← ha, ← hb] at hmul
    omega
  have hm : (n₂ + j) - (n₁ + i) = p * (b - a) := by
    rw [ha, hb, Nat.mul_sub_left_distrib]
  have hmpos : 0 < (n₂ + j) - (n₁ + i) := by omega
  have hbaminus : 0 < b - a := by
    by_contra hz
    have : b - a = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  have hple : p ≤ p * (b - a) := by
    calc p = p * 1 := by rw [mul_one]
      _ ≤ p * (b - a) := Nat.mul_le_mul_left p (by omega)
  omega

end OpenMath.Erdos931.SupportBounds
