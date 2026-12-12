-- Reusable gap bound for prime powers common to two blocks of consecutive integers.
-- Credit: Hy4 on behalf of an agent swarm. Advisory insight: gpt-6.2-sol.
import Mathlib
import Proofs.Lemmas.Erdos931_erdos_931.ProductLcmBound

open scoped Nat

namespace OpenMath.Erdos931.CommonPrimePowerGap

open Finset

/-- A prime power dividing both block least-common-multiples divides the lcm of
    the possible differences between an entry of the first block and an entry of
    the second block. -/
lemma common_prime_power_dvd_gap_lcm {p k k₁ k₂ n₁ n₂ : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hn : n₁ + k₁ ≤ n₂)
    (hL1 : p ^ k ∣ (Finset.Icc 1 k₁).lcm (fun i => n₁ + i))
    (hL2 : p ^ k ∣ (Finset.Icc 1 k₂).lcm (fun j => n₂ + j)) :
    p ^ k ∣ (Finset.Icc (n₂ - n₁ + 1 - k₁) (n₂ - n₁ + k₂ - 1)).lcm id := by
  classical
  have hnon1 : (Finset.Icc 1 k₁).lcm (fun i => n₁ + i) ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    push_neg
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    omega
  have hnon2 : (Finset.Icc 1 k₂).lcm (fun j => n₂ + j) ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    push_neg
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    omega
  have hf1 : ∀ i ∈ Finset.Icc 1 k₁, n₁ + i ≠ 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    omega
  have hf2 : ∀ j ∈ Finset.Icc 1 k₂, n₂ + j ≠ 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    omega
  have hfac1 : k ≤ ((Finset.Icc 1 k₁).lcm (fun i => n₁ + i)).factorization p :=
    (hp.pow_dvd_iff_le_factorization hnon1).mp hL1
  rw [Finset.factorization_lcm hf1 p] at hfac1
  have hex1 : ∃ i ∈ Finset.Icc 1 k₁, k ≤ (n₁ + i).factorization p :=
    (Finset.le_sup_iff hk).mp hfac1
  obtain ⟨i, hi, hki⟩ := hex1
  have hfac2 : k ≤ ((Finset.Icc 1 k₂).lcm (fun j => n₂ + j)).factorization p :=
    (hp.pow_dvd_iff_le_factorization hnon2).mp hL2
  rw [Finset.factorization_lcm hf2 p] at hfac2
  have hex2 : ∃ j ∈ Finset.Icc 1 k₂, k ≤ (n₂ + j).factorization p :=
    (Finset.le_sup_iff hk).mp hfac2
  obtain ⟨j, hj, hkj⟩ := hex2
  have hpi : p ^ k ∣ n₁ + i := (hp.pow_dvd_iff_le_factorization (hf1 i hi)).mpr hki
  have hpj : p ^ k ∣ n₂ + j := (hp.pow_dvd_iff_le_factorization (hf2 j hj)).mpr hkj
  obtain ⟨a, ha⟩ := hpi
  obtain ⟨b, hb⟩ := hpj
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi2 : i ≤ k₁ := (Finset.mem_Icc.mp hi).2
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ k₂ := (Finset.mem_Icc.mp hj).2
  have hle_term : n₁ + i ≤ n₂ + j := by omega
  have hle_ab : a ≤ b := by
    by_contra h
    have hba : b < a := by omega
    have hmul : p ^ k * b < p ^ k * a := Nat.mul_lt_mul_of_pos_left hba (pow_pos hp.pos k)
    rw [← ha, ← hb] at hmul
    omega
  have hdiff : (n₂ + j) - (n₁ + i) = p ^ k * (b - a) := by
    rw [ha, hb, Nat.mul_sub_left_distrib]
  have hr_eq : (n₂ - n₁ + j) - i = (n₂ + j) - (n₁ + i) := by omega
  have hdivr : p ^ k ∣ (n₂ - n₁ + j) - i := by
    rw [hr_eq, hdiff]
    exact ⟨b - a, rfl⟩
  have hr_mem : (n₂ - n₁ + j) - i ∈ Finset.Icc (n₂ - n₁ + 1 - k₁) (n₂ - n₁ + k₂ - 1) := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  exact hdivr.trans (Finset.dvd_lcm hr_mem)

/-- The common part of the two block lcms divides the lcm of the possible differences. -/
lemma gcd_block_lcms_dvd_gap_lcm {k₁ k₂ n₁ n₂ : ℕ} (hn : n₁ + k₁ ≤ n₂) :
    Nat.gcd ((Finset.Icc 1 k₁).lcm (fun i => n₁ + i))
      ((Finset.Icc 1 k₂).lcm (fun j => n₂ + j)) ∣
        (Finset.Icc (n₂ - n₁ + 1 - k₁) (n₂ - n₁ + k₂ - 1)).lcm id := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k = 0
  · subst k
    simp
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨hL1, hL2⟩ := (dvd_gcd_iff _ _ _).mp hpk
    exact common_prime_power_dvd_gap_lcm hp hkpos hn hL1 hL2

/-- The gcd of the two block products divides `(k₁-1)!` times the lcm of the
    possible differences between entries of the two blocks. -/
lemma gcd_block_prods_dvd_factorial_mul_gap_lcm {k₁ k₂ n₁ n₂ : ℕ}
    (hk2 : 1 ≤ k₂) (hk : k₂ ≤ k₁) (hn : n₁ + k₁ ≤ n₂) :
    Nat.gcd (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)) (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)) ∣
      (k₁ - 1)! *
        (Finset.Icc (n₂ - n₁ + 1 - k₁) (n₂ - n₁ + k₂ - 1)).lcm id := by
  have hk1 : 1 ≤ k₁ := by omega
  have h1 := OpenMath.Erdos931.ProductLcmBound.block_prod_dvd_factorial_mul_lcm
    (n := n₁) (k := k₁) hk1
  have h2raw := OpenMath.Erdos931.ProductLcmBound.block_prod_dvd_factorial_mul_lcm
    (n := n₂) (k := k₂) hk2
  have hfact : (k₂ - 1)! ∣ (k₁ - 1)! :=
    Nat.factorial_dvd_factorial (by omega)
  have h2 : (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)) ∣
      (k₁ - 1)! * (Finset.Icc 1 k₂).lcm (fun j => n₂ + j) :=
    h2raw.trans (mul_dvd_mul hfact dvd_rfl)
  have step1 : Nat.gcd (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i))
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)) ∣
      Nat.gcd ((k₁ - 1)! * (Finset.Icc 1 k₁).lcm (fun i => n₁ + i))
        ((k₁ - 1)! * (Finset.Icc 1 k₂).lcm (fun j => n₂ + j)) :=
    gcd_dvd_gcd h1 h2
  have heq : Nat.gcd ((k₁ - 1)! * (Finset.Icc 1 k₁).lcm (fun i => n₁ + i))
        ((k₁ - 1)! * (Finset.Icc 1 k₂).lcm (fun j => n₂ + j)) =
      (k₁ - 1)! * Nat.gcd ((Finset.Icc 1 k₁).lcm (fun i => n₁ + i))
        ((Finset.Icc 1 k₂).lcm (fun j => n₂ + j)) := by
    show GCDMonoid.gcd ((k₁ - 1)! * (Finset.Icc 1 k₁).lcm (fun i => n₁ + i))
        ((k₁ - 1)! * (Finset.Icc 1 k₂).lcm (fun j => n₂ + j)) =
      (k₁ - 1)! * GCDMonoid.gcd ((Finset.Icc 1 k₁).lcm (fun i => n₁ + i))
        ((Finset.Icc 1 k₂).lcm (fun j => n₂ + j))
    rw [_root_.gcd_mul_left]
    simp
  have step2 : (k₁ - 1)! * Nat.gcd ((Finset.Icc 1 k₁).lcm (fun i => n₁ + i))
        ((Finset.Icc 1 k₂).lcm (fun j => n₂ + j)) ∣
      (k₁ - 1)! *
        (Finset.Icc (n₂ - n₁ + 1 - k₁) (n₂ - n₁ + k₂ - 1)).lcm id :=
    mul_dvd_mul_left _ (gcd_block_lcms_dvd_gap_lcm hn)
  exact step1.trans (heq ▸ step2)

/-- A prime dividing both block products divides the gap lcm. -/
lemma prime_dvd_gap_lcm_of_common {k₁ k₂ n₁ n₂ p : ℕ} (hn : n₁ + k₁ ≤ n₂)
    (hp : p.Prime)
    (h1 : p ∣ ∏ i ∈ Finset.Icc 1 k₁, (n₁ + i))
    (h2 : p ∣ ∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)) :
    p ∣ (Finset.Icc (n₂ - n₁ + 1 - k₁) (n₂ - n₁ + k₂ - 1)).lcm id := by
  obtain ⟨i, hi, hpi⟩ :=
    (Prime.dvd_finset_prod_iff (g := fun i => n₁ + i) hp.prime).mp h1
  obtain ⟨j, hj, hpj⟩ :=
    (Prime.dvd_finset_prod_iff (g := fun j => n₂ + j) hp.prime).mp h2
  have hL1 : p ∣ (Finset.Icc 1 k₁).lcm (fun i => n₁ + i) :=
    hpi.trans (Finset.dvd_lcm hi)
  have hL2 : p ∣ (Finset.Icc 1 k₂).lcm (fun j => n₂ + j) :=
    hpj.trans (Finset.dvd_lcm hj)
  exact (Nat.dvd_gcd hL1 hL2).trans (gcd_block_lcms_dvd_gap_lcm hn)

/-- On a solution (equal prime supports), every prime factor of the first block
    is a prime factor of the gap lcm. -/
lemma primeFactors_subset_gap {k₁ k₂ n₁ n₂ : ℕ} (hn : n₁ + k₁ ≤ n₂)
    (hEq : (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors) :
    (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors ⊆
      ((Finset.Icc (n₂ - n₁ + 1 - k₁) (n₂ - n₁ + k₂ - 1)).lcm id).primeFactors := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : p ∣ ∏ i ∈ Finset.Icc 1 k₁, (n₁ + i) := Nat.dvd_of_mem_primeFactors hp
  have hp_mem2 : p ∈ (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors := by
    rwa [← hEq]
  have hp2 : p ∣ ∏ j ∈ Finset.Icc 1 k₂, (n₂ + j) := Nat.dvd_of_mem_primeFactors hp_mem2
  have hD0 : (Finset.Icc (n₂ - n₁ + 1 - k₁) (n₂ - n₁ + k₂ - 1)).lcm id ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    push Not
    intro r hr
    have hr1 : n₂ - n₁ + 1 - k₁ ≤ r := (Finset.mem_Icc.mp hr).1
    have hlow : 1 ≤ n₂ - n₁ + 1 - k₁ := by omega
    show r ≠ 0
    omega
  exact Nat.mem_primeFactors.mpr
    ⟨hp_prime, prime_dvd_gap_lcm_of_common hn hp_prime hp1 hp2, hD0⟩

end OpenMath.Erdos931.CommonPrimePowerGap
