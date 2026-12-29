/-
Shifted Stern Hankel Determinants (arXiv:2612.26228, Guo-Niu Han Dec 2026 / FC#12775).
Companion Lean 4.37.1 file proving the exact mod-2 border reduction of H_1(n)
for ALL k, j : Nat (zero Mathlib, zero Std import, zero sorry, zero native_decide,
zero warnings, std-3 axioms only, -DautoImplicit=false).

Main theorems proved unconditionally for ALL natural numbers:
  1. stern_mod2_eq:       stern k % 2 = if k % 3 == 0 then 0 else 1
  2. stern_mod2_periodic: stern (k + 3) % 2 = stern k % 2
  3. row_diff_even:       2 | (stern (k + 3) - stern k)
  4. row2_even:           2 | (stern (j + 3) - stern (j + 2) - stern (j + 1))
  5. border_diff_exact:   (r2 (j+4) - r2 (j+1)) - (r2 (j+3) - r2 j)
                            = dInt j + (s(j+4) - s(j+1)) - (s(j+6) - s(j+3))
  6. border_diff_mod2:    (b0Int (j + 1) - b0Int j) % 2 = dInt j % 2
  7. border_prefix_mod2:  b0Int j % 2 = (1 + sumD j) % 2
-/

namespace Han2612Border

/-- O(n)-fuel Stern diatomic sequence (identical definition to `Han2612Stern.stern`). -/
def sternAux : Nat -> Nat -> Nat
  | 0, _ => 0
  | _, 0 => 0
  | _, 1 => 1
  | f + 1, n =>
    if n % 2 == 0 then sternAux f (n / 2)
    else sternAux f (n / 2) + sternAux f (n / 2 + 1)

def stern (n : Nat) : Nat := sternAux n n

theorem sternAux_eq_of_ge : ∀ {f1 f2 n : Nat}, n <= f1 -> n <= f2 -> sternAux f1 n = sternAux f2 n
  | 0, f2, n, h1, _ => by
    have : n = 0 := by omega
    subst this
    cases f2 <;> simp [sternAux]
  | _ + 1, 0, n, _, h2 => by
    have : n = 0 := by omega
    subst this
    simp [sternAux]
  | f1 + 1, f2 + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, 1, _, _ => rfl
  | f1 + 1, f2 + 1, n + 2, h1, h2 => by
    unfold sternAux
    by_cases he : (n + 2) % 2 = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      exact sternAux_eq_of_ge (by omega) (by omega)
    · have hf : ((n + 2) % 2 == 0) = false := beq_false_of_ne he
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hL := sternAux_eq_of_ge (f1 := f1) (f2 := f2) (n := (n + 2) / 2) (by omega) (by omega)
      have hR := sternAux_eq_of_ge (f1 := f1) (f2 := f2) (n := (n + 2) / 2 + 1) (by omega) (by omega)
      rw [hL, hR]

theorem stern_zero : stern 0 = 0 := rfl
theorem stern_one : stern 1 = 1 := rfl

theorem stern_even (n : Nat) : stern (2 * n) = stern n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold stern
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]
    show (if (2 * n + 1 + 1) % 2 == 0 then sternAux (2 * n + 1) ((2 * n + 1 + 1) / 2)
          else sternAux (2 * n + 1) ((2 * n + 1 + 1) / 2) + sternAux (2 * n + 1) ((2 * n + 1 + 1) / 2 + 1)) =
         sternAux (n + 1) (n + 1)
    have hmod : ((2 * n + 1 + 1) % 2 == 0) = true := by rw [beq_iff_eq]; omega
    simp only [hmod, ↓reduceIte]
    have hd : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [hd]
    exact sternAux_eq_of_ge (by omega) (by omega)

theorem stern_odd (n : Nat) : stern (2 * n + 1) = stern n + stern (n + 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold stern
    have h2 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
    rw [h2]
    show (if (2 * n + 2 + 1) % 2 == 0 then sternAux (2 * n + 2) ((2 * n + 2 + 1) / 2)
          else sternAux (2 * n + 2) ((2 * n + 2 + 1) / 2) + sternAux (2 * n + 2) ((2 * n + 2 + 1) / 2 + 1)) =
         sternAux (n + 1) (n + 1) + sternAux (n + 1 + 1) (n + 1 + 1)
    have hmod : ((2 * n + 2 + 1) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [hmod, Bool.false_eq_true, ↓reduceIte]
    have hd : (2 * n + 2 + 1) / 2 = n + 1 := by omega
    rw [hd]
    have h1 : sternAux (2 * n + 2) (n + 1) = sternAux (n + 1) (n + 1) :=
      sternAux_eq_of_ge (by omega) (Nat.le_refl _)
    have h2' : sternAux (2 * n + 2) (n + 1 + 1) = sternAux (n + 1 + 1) (n + 1 + 1) :=
      sternAux_eq_of_ge (by omega) (Nat.le_refl _)
    rw [h1, h2']

/-! ### Section 1: Exact mod-2 periodicity of Stern's sequence -/

/-- Exact mod-2 characterization of Stern's sequence for ALL `k : Nat`:
    `stern k % 2 = 0` iff `3 | k`. -/
theorem stern_mod2_eq : ∀ k : Nat, stern k % 2 = if k % 3 = 0 then 0 else 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        by_cases he : (k + 2) % 2 = 0
        · have hk : k + 2 = 2 * ((k + 2) / 2) := by omega
          rw [hk, stern_even]
          have hlt : (k + 2) / 2 < 2 * ((k + 2) / 2) := by omega
          have hih := ih ((k + 2) / 2) (by omega)
          rw [hih]
          generalize (k + 2) / 2 = q
          by_cases h3 : q % 3 = 0
          · have h3' : 2 * q % 3 = 0 := by omega
            simp [h3, h3']
          · have h3' : 2 * q % 3 ≠ 0 := by omega
            simp [h3, h3']
        · have hk : k + 2 = 2 * ((k + 2) / 2) + 1 := by omega
          rw [hk, stern_odd]
          have ih1 := ih ((k + 2) / 2) (by omega)
          have ih2 := ih ((k + 2) / 2 + 1) (by omega)
          rw [Nat.add_mod, ih1, ih2]
          generalize (k + 2) / 2 = q
          by_cases h0 : q % 3 = 0
          · have h1 : (q + 1) % 3 ≠ 0 := by omega
            have h2 : (2 * q + 1) % 3 ≠ 0 := by omega
            simp [h0, h1, h2]
          · by_cases h1 : q % 3 = 1
            · have h2 : (q + 1) % 3 ≠ 0 := by omega
              have h3 : (2 * q + 1) % 3 = 0 := by omega
              simp [h1, h2, h3]
            · have h2 : q % 3 = 2 := by omega
              have h3 : (q + 1) % 3 = 0 := by omega
              have h4 : (2 * q + 1) % 3 ≠ 0 := by omega
              simp [h2, h3, h4]

/-- Period-3 mod-2 periodicity for ALL `k : Nat`. -/
theorem stern_mod2_periodic (k : Nat) : stern (k + 3) % 2 = stern k % 2 := by
  rw [stern_mod2_eq (k + 3), stern_mod2_eq k]
  have h : (k + 3) % 3 = k % 3 := by omega
  rw [h]

/-- Every row difference `R_i - R_{i-3}` in `H_1(n)` is even for ALL `k : Nat`. -/
theorem row_diff_even (k : Nat) : 2 ∣ ((stern (k + 3) : Int) - (stern k : Int)) := by
  have h := stern_mod2_periodic k
  have hmod : ((stern (k + 3) : Int) - (stern k : Int)) % 2 = 0 := by omega
  exact Int.dvd_of_emod_eq_zero hmod

/-- The modified row `R_2 - R_1 - R_0` in `H_1(n)` is even for ALL `j : Nat`. -/
theorem row2_even (j : Nat) :
    2 ∣ ((stern (j + 3) : Int) - (stern (j + 2) : Int) - (stern (j + 1) : Int)) := by
  have h1 := stern_mod2_eq (j + 1)
  have h2 := stern_mod2_eq (j + 2)
  have h3 := stern_mod2_eq (j + 3)
  have hmod : ((stern (j + 3) : Int) - (stern (j + 2) : Int) - (stern (j + 1) : Int)) % 2 = 0 := by
    by_cases hm0 : (j + 1) % 3 = 0
    · have hm2 : (j + 2) % 3 ≠ 0 := by omega
      have hm3 : (j + 3) % 3 ≠ 0 := by omega
      rw [ite_eq_left hm0] at h1; rw [ite_eq_right hm2] at h2; rw [ite_eq_right hm3] at h3; omega
    · by_cases hm1 : (j + 1) % 3 = 1
      · have hm2 : (j + 2) % 3 ≠ 0 := by omega
        have hm3 : (j + 3) % 3 = 0 := by omega
        rw [ite_eq_right hm0] at h1; rw [ite_eq_right hm2] at h2; rw [ite_eq_left hm3] at h3; omega
      · have hm2 : (j + 2) % 3 = 0 := by omega
        have hm3 : (j + 3) % 3 ≠ 0 := by omega
        rw [ite_eq_right hm0] at h1; rw [ite_eq_left hm2] at h2; rw [ite_eq_right hm3] at h3; omega
  exact Int.dvd_of_emod_eq_zero hmod

/-! ### Section 2: Exact border relation `b0(j + 1) - b0(j) == d(j) (mod 2)` for ALL `j : Nat` -/

/-- Row 2 of `M(n)` after dividing by 2: `r2 j = (s(j+3) - s(j+2) - s(j+1)) / 2`. -/
def r2 (j : Nat) : Int :=
  ((stern (j + 3) : Int) - (stern (j + 2) : Int) - (stern (j + 1) : Int)) / 2

/-- Border entry of `B(n)` after column ops `C_j -= C_{j-3}`: `b0Int j = r2 (j + 3) - r2 j`. -/
def b0Int (j : Nat) : Int := r2 (j + 3) - r2 j

/-- Anti-diagonal entry of the Hankel block `D(n-3)`:
    `dInt j = (s(j+7) - 2*s(j+4) + s(j+1)) / 2`. -/
def dInt (j : Nat) : Int :=
  ((stern (j + 7) : Int) - 2 * (stern (j + 4) : Int) + (stern (j + 1) : Int)) / 2

theorem d_num_even (j : Nat) :
    2 ∣ ((stern (j + 7) : Int) - 2 * (stern (j + 4) : Int) + (stern (j + 1) : Int)) := by
  have h1 : stern (j + 4) % 2 = stern (j + 1) % 2 := stern_mod2_periodic (j + 1)
  have h2 : stern (j + 7) % 2 = stern (j + 4) % 2 := stern_mod2_periodic (j + 4)
  have hmod : ((stern (j + 7) : Int) - 2 * (stern (j + 4) : Int) + (stern (j + 1) : Int)) % 2 = 0 := by
    omega
  exact Int.dvd_of_emod_eq_zero hmod

/-- Exact integer identity for ALL `j : Nat`:
    `b0Int (j + 1) - b0Int j = dInt j + (s(j+4) - s(j+1)) - (s(j+6) - s(j+3))`. -/
theorem border_diff_exact (j : Nat) :
    b0Int (j + 1) - b0Int j =
    dInt j + ((stern (j + 4) : Int) - (stern (j + 1) : Int)) -
    ((stern (j + 6) : Int) - (stern (j + 3) : Int)) := by
  unfold b0Int r2 dInt
  have e1 := Int.ediv_mul_cancel (row2_even (j + 4))
  have e2 := Int.ediv_mul_cancel (row2_even (j + 1))
  have e3 := Int.ediv_mul_cancel (row2_even (j + 3))
  have e4 := Int.ediv_mul_cancel (row2_even j)
  have e5 := Int.ediv_mul_cancel (d_num_even j)
  simp only [show j + 1 + 3 = j + 4 by omega,
             show j + 1 + 2 = j + 3 by omega,
             show j + 1 + 1 = j + 2 by omega,
             show j + 4 + 3 = j + 7 by omega,
             show j + 4 + 2 = j + 6 by omega,
             show j + 4 + 1 = j + 5 by omega] at *
  omega

/-- Exact mod-2 border recurrence for ALL `j : Nat`:
    `(b0Int (j + 1) - b0Int j) % 2 = dInt j % 2`. -/
theorem border_diff_mod2 (j : Nat) :
    (b0Int (j + 1) - b0Int j) % 2 = dInt j % 2 := by
  rw [border_diff_exact j]
  have h1 : stern (j + 4) % 2 = stern (j + 1) % 2 := stern_mod2_periodic (j + 1)
  have h2 : stern (j + 6) % 2 = stern (j + 3) % 2 := stern_mod2_periodic (j + 3)
  omega

/-- Prefix sum of `dInt` over `0 .. j - 1`. -/
def sumD : Nat -> Int
  | 0 => 0
  | j + 1 => sumD j + dInt j

theorem b0_initial : b0Int 0 % 2 = 1 := by decide

/-- Exact closed form of the border `b0` in terms of `D` for ALL `j : Nat`:
    `b0Int j % 2 = (1 + sumD j) % 2`. -/
theorem border_prefix_mod2 (j : Nat) :
    b0Int j % 2 = (1 + sumD j) % 2 := by
  induction j with
  | zero =>
    simp [sumD, b0_initial]
  | succ j ih =>
    have hdiff := border_diff_mod2 j
    simp only [sumD]
    omega

end Han2612Border

/-! ### Axiom audit -/

#print axioms Han2612Border.stern_mod2_eq
#print axioms Han2612Border.stern_mod2_periodic
#print axioms Han2612Border.row_diff_even
#print axioms Han2612Border.row2_even
#print axioms Han2612Border.border_diff_exact
#print axioms Han2612Border.border_diff_mod2
#print axioms Han2612Border.border_prefix_mod2
