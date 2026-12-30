import Han2612Stern
import Han2612Border

/- Separately reviewed statement locks. The probe also compares the elaborated
   types structurally so that different closed computations reducing to the
   same Boolean cannot silently replace one another. -/
namespace Spec
namespace Stern
open Han2612Stern

theorem sternAux_eq_of_ge : ∀ {f1 f2 n : Nat}, n ≤ f1 → n ≤ f2 → sternAux f1 n = sternAux f2 n :=
  @Han2612Stern.sternAux_eq_of_ge
theorem stern_zero : stern 0 = 0 := Han2612Stern.stern_zero
theorem stern_one : stern 1 = 1 := Han2612Stern.stern_one
theorem stern_even (n : Nat) : stern (2*n) = stern n := Han2612Stern.stern_even n
theorem stern_odd (n : Nat) : stern (2*n+1) = stern n + stern (n+1) := Han2612Stern.stern_odd n

theorem gSeq_func_eq (k : Nat) :
    gSeq k = coeff g2Seq k + coeff g2Seq ((k : Int) - 1) + coeff g2Seq ((k : Int) - 2) :=
  Han2612Stern.gSeq_func_eq k

theorem hSeq_func_eq (k : Nat) :
    coeff hSeq k + 2 * coeff hSeq ((k : Int) - 3) + coeff hSeq ((k : Int) - 6) =
    coeff h2Seq k + coeff h2Seq ((k : Int) - 1) + coeff h2Seq ((k : Int) - 2) :=
  Han2612Stern.hSeq_func_eq k

theorem han_period8_exact :
    checkStep A0 B0 C0 0 1 2 4 124 27 17 = true ∧
    checkStep 124 27 17 0 3 2 4 68 27 1 = true ∧
    checkStep 68 27 1 0 3 2 4 4 27 27 = true ∧
    checkStep 4 27 27 0 1 2 4 108 27 1 = true ∧
    checkStep 108 27 1 0 3 2 4 4 27 17 = true ∧
    checkStep 4 27 17 0 3 2 4 68 27 31 = true ∧
    checkStep 68 27 31 0 1 2 4 124 27 16 = true ∧
    checkStep 124 27 16 4 27 6 1024 A0 B0 C0 = true :=
  Han2612Stern.han_period8_exact

theorem hSeq_even_0_39 : (List.range 40).all (fun k => hSeq (k + 6) % 2 == 0) = true :=
  Han2612Stern.hSeq_even_0_39
theorem dSeq_quad_0_39 : (List.range 40).all (fun k => quadDefect k == 0) = true :=
  Han2612Stern.dSeq_quad_0_39
end Stern

namespace Border
open Han2612Border

theorem sternAux_eq_of_ge : ∀ {f1 f2 n : Nat}, n ≤ f1 → n ≤ f2 → sternAux f1 n = sternAux f2 n :=
  @Han2612Border.sternAux_eq_of_ge
theorem stern_zero : stern 0 = 0 := Han2612Border.stern_zero
theorem stern_one : stern 1 = 1 := Han2612Border.stern_one
theorem stern_even (n : Nat) : stern (2*n) = stern n := Han2612Border.stern_even n
theorem stern_odd (n : Nat) : stern (2*n+1) = stern n + stern (n+1) := Han2612Border.stern_odd n

theorem stern_mod2_eq : ∀ k : Nat, stern k % 2 = if k % 3 = 0 then 0 else 1 :=
  Han2612Border.stern_mod2_eq
theorem stern_mod2_periodic (k : Nat) : stern (k+3) % 2 = stern k % 2 :=
  Han2612Border.stern_mod2_periodic k
theorem row_diff_even (k : Nat) : 2 ∣ ((stern (k+3) : Int) - stern k) :=
  Han2612Border.row_diff_even k
theorem row2_even (j : Nat) : 2 ∣ ((stern (j+3) : Int) - stern (j+2) - stern (j+1)) :=
  Han2612Border.row2_even j
theorem d_num_even (j : Nat) : 2 ∣ ((stern (j+7) : Int) - 2 * (stern (j+4) : Int) + stern (j+1)) :=
  Han2612Border.d_num_even j
theorem border_diff_exact (j : Nat) :
    b0Int (j+1) - b0Int j =
    dInt j + ((stern (j+4) : Int) - stern (j+1)) - ((stern (j+6) : Int) - stern (j+3)) :=
  Han2612Border.border_diff_exact j
theorem border_diff_mod2 (j : Nat) : (b0Int (j+1) - b0Int j) % 2 = dInt j % 2 :=
  Han2612Border.border_diff_mod2 j
theorem b0_initial : b0Int 0 % 2 = 1 := Han2612Border.b0_initial
theorem border_prefix_mod2 (j : Nat) : b0Int j % 2 = (1 + sumD j) % 2 :=
  Han2612Border.border_prefix_mod2 j
end Border

open Han2612Stern

theorem initial_masks : A0 = 64 ∧ B0 = 27 ∧ C0 = 31 := by decide
theorem wide_product : pmul 3 (1 <<< 40) = 3 <<< 40 := by decide

theorem same_stern (n : Nat) : stern n = Han2612Border.stern n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      by_cases he : (k+2) % 2 = 0
      · have h : k+2 = 2 * ((k+2) / 2) := by omega
        rw [h, stern_even, Han2612Border.stern_even, ih _ (by omega)]
      · have h : k+2 = 2 * ((k+2) / 2) + 1 := by omega
        rw [h, stern_odd, Han2612Border.stern_odd, ih _ (by omega), ih _ (by omega)]

theorem same_numerator (k : Nat) : hSeq (k+6) = 2 * Han2612Border.dInt k := by
  have h := Int.ediv_mul_cancel (Han2612Border.d_num_even k)
  unfold hSeq coeff gSeq Han2612Border.dInt
  simp only [ite_eq_right (show ¬ ((k+6 : Nat) : Int) < 0 by omega),
    ite_eq_right (show ¬ (((k+6 : Nat) : Int) - 3 < 0) by omega),
    ite_eq_right (show ¬ (((k+6 : Nat) : Int) - 6 < 0) by omega),
    Int.toNat_natCast, show (((k+6 : Nat) : Int) - 3).toNat = k+3 by omega,
    show (((k+6 : Nat) : Int) - 6).toNat = k by omega, same_stern]
  exact h.symm.trans (Int.mul_comm _ _)
end Spec
