-- Conditional reduction of Erdos317.erdos_317.variants.claim2 to an eventual
-- prime-power obstruction. Credit: Hy4 on behalf of an agent swarm.
import Mathlib
import FormalConjectures.ErdosProblems.«317»

namespace OpenMath.Erdos317Congruence

open Finset

theorem pow_dvd_of_mul_dvd_mul {q : ℕ} (hq : Nat.Prime q) :
    ∀ b x y : ℕ, q ^ b ∣ x * y → ¬ q ∣ y → q ^ b ∣ x := by
  intro b
  induction b with
  | zero => intro x y _ _; simp
  | succ c ih =>
    intro x y h hy
    have hqp : q ∣ q ^ (c + 1) := by rw [pow_succ]; exact Nat.dvd_mul_left _ _
    have hxy' : (((x : ℕ) : ZMod q)) * ((y : ℕ) : ZMod q) = 0 := by
      have := (ZMod.natCast_eq_zero_iff (x * y) q).mpr (hqp.trans h)
      simpa using this
    have hy' : ((y : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      exact hy ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have hx' : ((x : ℕ) : ZMod q) = 0 := by
      haveI : Fact (Nat.Prime q) := ⟨hq⟩
      exact (mul_eq_zero.mp hxy').resolve_right hy'
    have hqpos : 0 < q := by have := hq.two_le; omega
    obtain ⟨x', hx'⟩ : ∃ x', x = q * x' :=
      (ZMod.natCast_eq_zero_iff _ _).mp hx'
    subst hx'
    have hstep : q ^ c ∣ x' * y := by
      have h2 : q * q ^ c ∣ q * (x' * y) := by
        simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
      obtain ⟨z, hz⟩ := h2
      refine ⟨z, ?_⟩
      simp only [Nat.mul_assoc] at hz
      exact Nat.mul_left_cancel hqpos hz
    have h5 : q ^ c ∣ x' := ih x' y hstep hy
    have h6 : q ^ c * q ∣ x' * q := mul_dvd_mul h5 (dvd_refl q)
    simpa [pow_succ, Nat.mul_comm] using h6

theorem divisor_of_qpow_eq_qpow {n a q x : ℕ} (hlo : q ^ a ≤ n) (hhi : 2 * q ^ a > n)
    (hx1 : 1 ≤ x) (hxd : x ≤ n) (hd : q ^ a ∣ x) : x = q ^ a := by
  obtain ⟨u, hu⟩ := hd
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hz | hp
    · rw [hz, Nat.mul_zero] at hu
      omega
    · exact hp
  have hu2 : u < 2 := by
    rcases Nat.lt_trichotomy u 2 with h | h | h
    · exact h
    · exfalso
      subst h
      have hlt' : 2 * q ^ a ≤ x := by rw [hu]; omega
      omega
    · exfalso
      have hlt : 2 * q ^ a ≤ u * q ^ a := Nat.mul_le_mul (Nat.le_of_lt h) (le_refl _)
      have hlt' : 2 * q ^ a ≤ x := by
        calc 2 * q ^ a ≤ u * q ^ a := hlt
          _ = x := by rw [hu, Nat.mul_comm]
      omega
  have hu3 : u = 1 := by omega
  have hx : x = q ^ a := by rw [hu, hu3, Nat.mul_one]
  exact hx

theorem lcm_obstruction {n M a q : ℕ} (hq : Nat.Prime q) (ha : 1 ≤ a)
    (hMn : ∀ k : Fin n, (k.val + 1) ∣ M) (hM0 : 0 < M)
    (hqa : q ^ a ∣ M) (hqa1 : ¬ q ^ (a + 1) ∣ M)
    (hlo : q ^ a ≤ n) (hhi : 2 * q ^ a > n) (hn2 : 2 ≤ n) :
    ∀ k : Fin n, (k.val + 1 : ℕ) ≠ q ^ a → q ∣ M / (k.val + 1) ∧
      ¬ q ∣ M / q ^ a := by
  have hqpos : 0 < q ^ a := by
    have hkey : ∀ b : ℕ, 0 < q ^ b := by
      intro b
      induction b with
      | zero => simp
      | succ c ih => rw [pow_succ]; exact Nat.mul_pos ih (by have := hq.two_le; omega)
    exact hkey a
  refine fun k hk => ⟨?_, ?_⟩
  · by_contra hcon
    have hqa' : ¬ q ^ a ∣ k.val + 1 := by
      intro h
      exact hk (divisor_of_qpow_eq_qpow hlo hhi (by omega) (by omega) h)
    have hcl : q ^ a ∣ (k.val + 1) * (M / (k.val + 1)) := by
      have h1 : (k.val + 1) * (M / (k.val + 1)) = M := Nat.mul_div_cancel' (hMn k)
      rw [h1]
      exact hqa
    exact absurd (pow_dvd_of_mul_dvd_mul hq a (k.val + 1) (M / (k.val + 1)) hcl hcon) hqa'
  · intro hq'
    obtain ⟨e, he⟩ := hq'
    have h1 : M = q ^ a * (q * e) := by
      have := Nat.mul_div_cancel' hqa
      rw [he] at this
      exact this.symm
    have h2 : q ^ (a + 1) ∣ M := by
      have h3 : q ^ a * (q * e) = q ^ (a + 1) * e := by rw [pow_succ]; ring
      rw [h3] at h1
      exact ⟨e, h1⟩
    exact hqa1 h2

/-- A signed representation of +1 by the integers M/k forces the congruence
    (M / q^a)^2 = 1 modulo q, when q^a is the unique top-half power of q. -/
theorem signed_sum_congruence {n M a q : ℕ} (hq : Nat.Prime q) (ha : 1 ≤ a)
    (hMn : ∀ k : Fin n, (k.val + 1) ∣ M) (hM0 : 0 < M)
    (hqa : q ^ a ∣ M) (hqa1 : ¬ q ^ (a + 1) ∣ M)
    (hlo : q ^ a ≤ n) (hhi : 2 * q ^ a > n) (hn2 : 2 ≤ n)
    (δ : Fin n → ℤ) (hδ : ∀ i, δ i = -1 ∨ δ i = 0 ∨ δ i = 1)
    (hrep : (∑ i : Fin n, δ i * (M / (i.val + 1) : ℕ) : ℤ) = 1) :
    (((M / q ^ a : ℕ) : ZMod q) ^ 2 = 1) := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  let Q := q ^ a
  have hQpos : 0 < Q := by
    dsimp [Q]
    have hkey : ∀ b : ℕ, 0 < q ^ b := by
      intro b; induction b with
      | zero => simp
      | succ c ih => rw [pow_succ]; exact Nat.mul_pos ih (by have := hq.two_le; omega)
    exact hkey a
  let k0 : Fin n := ⟨Q - 1, by dsimp [Q]; omega⟩
  have hk0val : k0.val + 1 = Q := by dsimp [k0]; omega
  have hzero : ∀ i : Fin n, i ≠ k0 → ((M / (i.val + 1) : ℕ) : ZMod q) = 0 := by
    intro i hi
    have hneq : i.val + 1 ≠ q ^ a := by
      intro heq
      apply hi
      ext
      dsimp [k0, Q] at hk0val ⊢
      omega
    have hd := (lcm_obstruction hq ha hMn hM0 hqa hqa1 hlo hhi hn2 i hneq).1
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hZ : (∑ i : Fin n, (δ i : ZMod q) * ((M / (i.val + 1) : ℕ) : ZMod q)) = 1 := by
    have hcast := congrArg (fun z : ℤ => (z : ZMod q)) hrep
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hcast
  have hsingle : (δ k0 : ZMod q) * ((M / Q : ℕ) : ZMod q) = 1 := by
    have hs := hZ
    rw [Finset.sum_eq_single k0] at hs
    · simpa [hk0val, Q] using hs
    · intro i hi hik
      rw [hzero i hik, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ k0)).elim
  rcases hδ k0 with hkm | hkm | hkm
  · have hneg : -((M / Q : ℕ) : ZMod q) = 1 := by simpa [hkm] using hsingle
    have hu : ((M / Q : ℕ) : ZMod q) = -1 := by
      calc ((M / Q : ℕ) : ZMod q) = -(-((M / Q : ℕ) : ZMod q)) := by ring
        _ = -1 := by rw [hneg]
    rw [hu]
    ring
  · have hz : (0 : ZMod q) = 1 := by simpa [hkm] using hsingle
    exact (zero_ne_one hz).elim
  · have hu : ((M / Q : ℕ) : ZMod q) = 1 := by simpa [hkm] using hsingle
    rw [hu]
    norm_num

end OpenMath.Erdos317Congruence


namespace OpenMath.Erdos317Bridge

open Finset

lemma div_cast_eq {B d : ℕ} (hd : d ∣ B) (hdpos : 0 < d) :
    ((B / d : ℕ) : ℚ) = (B : ℚ) / (d : ℚ) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  rw [eq_div_iff hdq]
  exact_mod_cast Nat.div_mul_cancel hd

/-- Equality of a signed reciprocal sum with 1/M, where M = lcm(1..n), gives
    an exact signed representation of the integer 1 by the weights M/k. -/
lemma rational_eq_one_div_to_int {n M : ℕ} (hM : M = (Finset.Icc 1 n).lcm id) (hM0 : 0 < M)
    (δ : Fin n → ℤ)
    (hsum : (∑ k : Fin n, (δ k : ℚ) / (k.val + 1)) = 1 / (M : ℚ)) :
    (∑ k : Fin n, δ k * (M / (k.val + 1) : ℕ) : ℤ) = 1 := by
  have hdiv : ∀ k : Fin n, (k.val + 1) ∣ M := by
    intro k
    rw [hM]
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hmul := congrArg (fun q : ℚ => q * (M : ℚ)) hsum
  have hleft : (∑ k : Fin n, (δ k : ℚ) / (k.val + 1)) * (M : ℚ) =
      ∑ k : Fin n, (δ k : ℚ) * (M / (k.val + 1) : ℕ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [div_cast_eq (hdiv k) (by omega : 0 < k.val + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hright : (1 / (M : ℚ)) * (M : ℚ) = 1 := by
    field_simp [hMq]
  have hsumQ : (∑ k : Fin n, (δ k : ℚ) * (M / (k.val + 1) : ℕ)) = 1 := by
    rw [← hright, ← hleft]
    exact hmul
  have hcastQ : ((∑ k : Fin n, δ k * (M / (k.val + 1) : ℕ) : ℤ) : ℚ) = 1 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hsumQ
  exact_mod_cast hcastQ

end OpenMath.Erdos317Bridge

namespace OpenMath.Erdos317Final

/-- A top-half prime power whose congruence fails rules out the critical magnitude
    |sum| = 1/M for every ternary signed reciprocal sum. -/
lemma no_critical_value {n M a q : ℕ} (hM : M = (Finset.Icc 1 n).lcm id) (hM0 : 0 < M)
    (hq : Nat.Prime q) (ha : 1 ≤ a)
    (hqa : q ^ a ∣ M) (hqa1 : ¬ q ^ (a + 1) ∣ M)
    (hlo : q ^ a ≤ n) (hhi : 2 * q ^ a > n) (hn2 : 2 ≤ n)
    (hobs : ((M / q ^ a : ℕ) : ZMod q) ^ 2 ≠ 1)
    (δ : Fin n → ℤ) (hδ : ∀ i, δ i = -1 ∨ δ i = 0 ∨ δ i = 1) :
    |(∑ k : Fin n, (δ k : ℚ) / (k.val + 1))| ≠ 1 / (M : ℚ) := by
  have hMn : ∀ k : Fin n, (k.val + 1) ∣ M := by
    intro k
    rw [hM]
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  intro hcrit
  have hpos : 0 ≤ (1 / (M : ℚ)) := by positivity
  rcases (abs_eq hpos).mp hcrit with hplus | hminus
  · have hrep := OpenMath.Erdos317Bridge.rational_eq_one_div_to_int hM hM0 δ hplus
    have hcong := OpenMath.Erdos317Congruence.signed_sum_congruence hq ha hMn hM0 hqa hqa1 hlo hhi hn2 δ hδ hrep
    exact hobs hcong
  · let δ' : Fin n → ℤ := fun i => -δ i
    have hδ' : ∀ i, δ' i = -1 ∨ δ' i = 0 ∨ δ' i = 1 := by
      intro i
      dsimp [δ']
      rcases hδ i with h | h | h <;> omega
    have hsum' : (∑ k : Fin n, (δ' k : ℚ) / (k.val + 1)) = 1 / (M : ℚ) := by
      dsimp [δ']
      simpa only [Int.cast_neg, neg_div, Finset.sum_neg_distrib, neg_neg] using congrArg Neg.neg hminus
    have hrep := OpenMath.Erdos317Bridge.rational_eq_one_div_to_int hM hM0 δ' hsum'
    have hcong := OpenMath.Erdos317Congruence.signed_sum_congruence hq ha hMn hM0 hqa hqa1 hlo hhi hn2 δ' hδ' hrep
    exact hobs hcong

end OpenMath.Erdos317Final

namespace OpenMath.Erdos317Strict

/-- The weak inequality plus a failing top-half congruence gives strict inequality. -/
lemma strict_of_weak_and_obstruction {n M a q : ℕ} (hM : M = (Finset.Icc 1 n).lcm id)
    (hM0 : 0 < M) (hq : Nat.Prime q) (ha : 1 ≤ a)
    (hqa : q ^ a ∣ M) (hqa1 : ¬ q ^ (a + 1) ∣ M)
    (hlo : q ^ a ≤ n) (hhi : 2 * q ^ a > n) (hn2 : 2 ≤ n)
    (hobs : ((M / q ^ a : ℕ) : ZMod q) ^ 2 ≠ 1)
    (δq : Fin n → ℚ) (hδq : δq '' Set.univ ⊆ {-1, 0, 1})
    (hweak : 1 / (M : ℚ) ≤ |∑ k : Fin n, δq k / (k.val + 1)|) :
    |∑ k : Fin n, δq k / (k.val + 1)| > 1 / (M : ℚ) := by
  let δz : Fin n → ℤ := fun i => if δq i = 1 then 1 else if δq i = -1 then -1 else 0
  have hδz : ∀ i, δz i = -1 ∨ δz i = 0 ∨ δz i = 1 := by
    intro i
    have hi := hδq ⟨i, trivial, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with hi | hi | hi <;> norm_num [δz, hi]
  have hsum : (∑ k : Fin n, (δz k : ℚ) / (k.val + 1)) =
      ∑ k : Fin n, δq k / (k.val + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkq := hδq ⟨k, trivial, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hkq
    rcases hkq with hkq | hkq | hkq <;> norm_num [δz, hkq]
  have hno := OpenMath.Erdos317Final.no_critical_value hM hM0 hq ha hqa hqa1 hlo hhi hn2 hobs δz hδz
  have hno' : |∑ k : Fin n, δq k / (k.val + 1)| ≠ 1 / (M : ℚ) := by
    rw [← hsum]
    exact hno
  exact lt_of_le_of_ne hweak (Ne.symm hno')

end OpenMath.Erdos317Strict

namespace OpenMath.Erdos317Conditional

open Filter

def EvObstruction : Prop :=
  ∀ᶠ n in atTop, ∃ q a : ℕ, Nat.Prime q ∧ 1 ≤ a ∧ q ^ a ≤ n ∧ n < 2 * q ^ a ∧
    0 < (Finset.Icc 1 n).lcm id ∧ ¬ q ^ (a + 1) ∣ (Finset.Icc 1 n).lcm id ∧
    ((((Finset.Icc 1 n).lcm id) / q ^ a : ℕ) : ZMod q) ^ 2 ≠ 1

theorem claim2_of_eventual_obstruction (h : EvObstruction) :
    type_of% @Erdos317.erdos_317.variants.claim2 := by
  filter_upwards [h, Erdos317.claim2_inequality, eventually_ge_atTop 5] with n hn hweak hn5
  intro δ hδ hnz
  rcases hn with ⟨q, a, hq, ha, hlo, hhi, hMpos, hqa1, hobs⟩
  let M := (Finset.Icc 1 n).lcm id
  have hM0 : 0 < M := by simpa [M] using hMpos
  have hqa : q ^ a ∣ M := by
    dsimp [M]
    have hpos : 0 < q ^ a := pow_pos hq.pos _
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpos, hlo⟩)
  exact OpenMath.Erdos317Strict.strict_of_weak_and_obstruction (n := n) (M := M) (a := a) (q := q)
    rfl hM0 hq ha hqa hqa1 hlo hhi (by omega) hobs δ hδ (hweak δ hδ hnz)

end OpenMath.Erdos317Conditional
