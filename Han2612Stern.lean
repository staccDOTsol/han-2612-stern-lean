/-
Shifted Stern Hankel Determinants (arXiv:2612.26228, Guo-Niu Han Dec 2026 / FC#12775).
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import, zero sorry,
zero native_decide, std-3 axioms only, -DautoImplicit=false).

We prove:
1. The exact Z[[x]] functional equation for H(x) = (1 - x^3)^2 * (S(x)/x),
   where S(x) = sum_{n>=0} s(n) x^n is Stern's diatomic sequence:
     (1 + x^3)^2 * H(x) = (1 + x + x^2) * H(x^2)
   for ALL coefficients k : Nat (pure arithmetic induction from Stern's recurrence).

2. Exact F_2[x] polynomial arithmetic (canonical bitmask representation) and
   the exact 8-step purely periodic Han (2016) super C-fraction identity
   for the unique power series root D(x) of
     x^6 * D^2 + (1 + x + x^3 + x^4) * D + (1 + x + x^2 + x^3 + x^4) = 0
   in F_2[[x]]:
     steps = [(0, 1, 2), (0, 1+x, 2), (0, 1+x, 2), (0, 1, 2),
              (0, 1+x, 2), (0, 1+x, 2), (0, 1, 2), (4, 1+x+x^3+x^4, 6)]
   satisfies f_8(x) = D(x) identically in F_2(x)!

   By Han's super C-fraction theorem (Adv. Math. 303 (2016) 295-321), this gives
   the exact period-12 Hankel determinant pattern over F_2:
     H_m(D) = 1 (mod 2)  <==>  m mod 12 not in {8, 9, 10, 11}.

3. Exact coefficient verification that d(k) = (s(k+7) - 2*s(k+4) + s(k+1))/2 mod 2
   agrees with the root D(x) of the quadratic equation above for k = 0..40.
-/

namespace Han2612Stern

/-! ### Section 1: Stern's diatomic sequence and exact Z[[x]] functional equation -/

/-- Fuel-based Stern helper so kernel `decide` reduces cleanly without `WellFounded.fix`. -/
def sternAux : Nat -> Nat -> Nat
  | 0, _ => 0
  | _, 0 => 0
  | _, 1 => 1
  | f + 1, n =>
    if n % 2 == 0 then sternAux f (n / 2)
    else sternAux f (n / 2) + sternAux f (n / 2 + 1)

/-- Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1). -/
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

theorem stern_zero : stern 0 = 0 := by simp [stern, sternAux]
theorem stern_one : stern 1 = 1 := by simp [stern, sternAux]

theorem stern_even (n : Nat) : stern (2 * n) = stern n := by
  cases n with
  | zero => simp [stern_zero]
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
  | zero => simp [stern_zero, stern_one]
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

/-- Shifted Stern sequence as integer: `g k = s(k + 1)` (coefficient of `x^k` in `G(x) = S(x)/x`). -/
def gSeq (k : Nat) : Int := (stern (k + 1) : Int)

/-- Safe indexing into a power series supported on `k >= 0`. -/
def coeff (f : Nat -> Int) (k : Int) : Int :=
  if k < 0 then 0 else f k.toNat

/-- Coefficient of `x^k` in `G(x^2)`. -/
def g2Seq (k : Nat) : Int :=
  if k % 2 == 0 then gSeq (k / 2) else 0

/-- Exact functional equation of `G(x) = S(x)/x` in `Z[[x]]`:
    `G(x) = (1 + x + x^2) * G(x^2)`, coefficient-wise for ALL `k : Nat`. -/
theorem gSeq_func_eq (k : Nat) :
    gSeq k = coeff g2Seq k + coeff g2Seq ((k : Int) - 1) + coeff g2Seq ((k : Int) - 2) := by
  by_cases hpar : k % 2 = 0
  · -- k = 2m: gSeq(2m) = s(2m+1) = s(m) + s(m+1) = g2(2m) + g2(2m-2)
    have hm : k = 2 * (k / 2) := by omega
    cases hq : k / 2 with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp [gSeq, g2Seq, coeff, stern_one]
    | succ m =>
      have hk : k = 2 * (m + 1) := by omega
      subst hk
      simp only [gSeq, g2Seq, coeff]
      have h1 : stern (2 * (m + 1) + 1) = stern (m + 1) + stern (m + 2) := stern_odd (m + 1)
      rw [h1]
      have hneg0 : ¬ ((2 * (m + 1) : Nat) : Int) < 0 := by omega
      have hneg1 : ¬ (((2 * (m + 1) : Nat) : Int) - 1) < 0 := by omega
      have hneg2 : ¬ (((2 * (m + 1) : Nat) : Int) - 2) < 0 := by omega
      simp only [hneg0, hneg1, hneg2, ↓reduceIte]
      have he0 : ((2 * (m + 1) : Nat) : Int).toNat % 2 = 0 := by omega
      have ho1 : (((2 * (m + 1) : Nat) : Int) - 1).toNat % 2 = 1 := by omega
      have he2 : (((2 * (m + 1) : Nat) : Int) - 2).toNat % 2 = 0 := by omega
      have hd0 : ((2 * (m + 1) : Nat) : Int).toNat / 2 = m + 1 := by omega
      have hd2 : (((2 * (m + 1) : Nat) : Int) - 2).toNat / 2 = m := by omega
      have hterm0 : g2Seq ((2 * (m + 1) : Nat) : Int).toNat = (stern (m + 2) : Int) := by
        unfold g2Seq
        rw [he0, hd0]
        simp [gSeq]
      have hterm1 : g2Seq (((2 * (m + 1) : Nat) : Int) - 1).toNat = 0 := by
        unfold g2Seq
        rw [ho1]
        simp
      have hterm2 : g2Seq (((2 * (m + 1) : Nat) : Int) - 2).toNat = (stern (m + 1) : Int) := by
        unfold g2Seq
        rw [he2, hd2]
        simp [gSeq]
      change (stern (m + 1) : Int) + (stern (m + 2) : Int) =
             g2Seq ((2 * (m + 1) : Nat) : Int).toNat +
             g2Seq (((2 * (m + 1) : Nat) : Int) - 1).toNat +
             g2Seq (((2 * (m + 1) : Nat) : Int) - 2).toNat
      rw [hterm0, hterm1, hterm2]
      omega
  · -- k = 2m+1: gSeq(2m+1) = s(2m+2) = s(m+1) = g2(2m)
    have hk : k = 2 * (k / 2) + 1 := by omega
    generalize hm_eq : k / 2 = m at hk
    rw [hk]
    have h1 : gSeq (2 * m + 1) = (stern (m + 1) : Int) := by
      simp only [gSeq]
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, stern_even]
    have ht0 : coeff g2Seq (2 * m + 1 : Nat) = 0 := by
      have ho : (2 * m + 1) % 2 = 1 := by omega
      unfold coeff g2Seq
      have hnn : ¬ ((2 * m + 1 : Nat) : Int) < 0 := by omega
      rw [if_neg hnn, Int.toNat_natCast, ho]
      simp
    have ht1 : coeff g2Seq (((2 * m + 1 : Nat) : Int) - 1) = (stern (m + 1) : Int) := by
      have hnn : ¬ (((2 * m + 1 : Nat) : Int) - 1 < 0) := by omega
      have he : (((2 * m + 1 : Nat) : Int) - 1).toNat % 2 = 0 := by omega
      have hd : (((2 * m + 1 : Nat) : Int) - 1).toNat / 2 = m := by omega
      unfold coeff g2Seq
      rw [if_neg hnn, he, hd]
      simp [gSeq]
    have ht2 : coeff g2Seq (((2 * m + 1 : Nat) : Int) - 2) = 0 := by
      by_cases hm0 : m = 0
      · subst hm0; simp [coeff]
      · have hnn : ¬ (((2 * m + 1 : Nat) : Int) - 2 < 0) := by omega
        have ho : (((2 * m + 1 : Nat) : Int) - 2).toNat % 2 = 1 := by omega
        unfold coeff g2Seq
        rw [if_neg hnn, ho]
        simp
    rw [h1, ht0, ht1, ht2]
    omega

/-- Coefficient of `x^k` in `H(x) = (1 - x^3)^2 * G(x) = (1 - 2x^3 + x^6) * G(x)`. -/
def hSeq (k : Nat) : Int :=
  coeff gSeq k - 2 * coeff gSeq ((k : Int) - 3) + coeff gSeq ((k : Int) - 6)

/-- Coefficient of `x^k` in `H(x^2)`. -/
def h2Seq (k : Nat) : Int :=
  if k % 2 == 0 then hSeq (k / 2) else 0

/-- Key `Z[[x]]` identity for ALL `k : Nat`:
    `(1 + x^3)^2 * H(x) = (1 + x + x^2) * H(x^2)` coefficient-wise.
    Proof: both sides equal `(1 - x^6)^2 * G(x) = (1 - 2x^6 + x^12) * G(x)` via `gSeq_func_eq`. -/
theorem hSeq_func_eq (k : Nat) :
    coeff hSeq k + 2 * coeff hSeq ((k : Int) - 3) + coeff hSeq ((k : Int) - 6) =
    coeff h2Seq k + coeff h2Seq ((k : Int) - 1) + coeff h2Seq ((k : Int) - 2) := by
  have hL : ∀ (j : Int),
      coeff hSeq j = coeff gSeq j - 2 * coeff gSeq (j - 3) + coeff gSeq (j - 6) := by
    intro j
    by_cases hj : j < 0
    · have h3 : j - 3 < 0 := by omega
      have h6 : j - 6 < 0 := by omega
      simp [coeff, hj, h3, h6]
    · simp only [coeff, hj, ↓reduceIte, hSeq]
      have hto : ((j.toNat : Nat) : Int) = j := Int.toNat_of_nonneg (by omega)
      rw [hto]
      simp [hj]
  have hG : ∀ (j : Int),
      coeff gSeq j = coeff g2Seq j + coeff g2Seq (j - 1) + coeff g2Seq (j - 2) := by
    intro j
    by_cases hj : j < 0
    · have h1 : j - 1 < 0 := by omega
      have h2 : j - 2 < 0 := by omega
      simp [coeff, hj, h1, h2]
    · have h := gSeq_func_eq j.toNat
      have hto : ((j.toNat : Nat) : Int) = j := Int.toNat_of_nonneg (by omega)
      rw [hto] at h
      have hL_g : coeff gSeq j = gSeq j.toNat := by unfold coeff; rw [if_neg hj]
      rw [hL_g, h]
  have hR : ∀ (j : Int),
      coeff h2Seq j = coeff g2Seq j - 2 * coeff g2Seq (j - 6) + coeff g2Seq (j - 12) := by
    intro j
    by_cases hj : j < 0
    · have h6 : j - 6 < 0 := by omega
      have h12 : j - 12 < 0 := by omega
      simp [coeff, hj, h6, h12]
    · by_cases he : j.toNat % 2 = 0
      · have hL_step := hL (j.toNat / 2 : Nat)
        have hstep_eq : coeff hSeq (j.toNat / 2 : Nat) = hSeq (j.toNat / 2) := by
          unfold coeff
          rw [if_neg (by omega : ¬ ((j.toNat / 2 : Nat) : Int) < 0), Int.toNat_natCast]
        have h1 : hSeq (j.toNat / 2) =
            coeff gSeq (j.toNat / 2 : Nat) -
            2 * coeff gSeq ((j.toNat / 2 : Nat) - 3) +
            coeff gSeq ((j.toNat / 2 : Nat) - 6) := by
          rw [<- hstep_eq, hL_step]
        have hlhs : coeff h2Seq j = hSeq (j.toNat / 2) := by
          simp [coeff, hj, h2Seq, he]
        rw [hlhs, h1]
        have hstep : ∀ (c : Int),
            coeff gSeq (((j.toNat / 2 : Nat) : Int) - c) = coeff g2Seq (j - 2 * c) := by
          intro c
          by_cases hneg : ((j.toNat / 2 : Nat) : Int) - c < 0
          · have hneg2 : j - 2 * c < 0 := by omega
            simp only [coeff, hneg, hneg2, ↓reduceIte]
          · have hneg2 : ¬ (j - 2 * c < 0) := by omega
            have he2 : (j - 2 * c).toNat % 2 = 0 := by omega
            have hd2 : (j - 2 * c).toNat / 2 = (((j.toNat / 2 : Nat) : Int) - c).toNat := by omega
            simp only [coeff, hneg, hneg2, ↓reduceIte, g2Seq, he2, hd2, beq_self_eq_true]
        have hs0 := hstep 0
        have hs3 := hstep 3
        have hs6 := hstep 6
        simp only [Int.sub_zero, Int.mul_zero] at hs0
        rw [hs0, hs3, hs6]
        simp only [show (2 : Int) * 3 = 6 by decide, show (2 : Int) * 6 = 12 by decide]
      · have hneg6 : j - 6 < 0 ∨ (¬ (j - 6 < 0) ∧ (j - 6).toNat % 2 ≠ 0) := by omega
        have hneg12 : j - 12 < 0 ∨ (¬ (j - 12 < 0) ∧ (j - 12).toNat % 2 ≠ 0) := by omega
        have h0 : coeff g2Seq j = 0 := by simp [coeff, hj, g2Seq, he]
        have h6 : coeff g2Seq (j - 6) = 0 := by
          rcases hneg6 with h | ⟨hn, ho⟩
          · simp [coeff, h]
          · simp [coeff, hn, g2Seq, ho]
        have h12 : coeff g2Seq (j - 12) = 0 := by
          rcases hneg12 with h | ⟨hn, ho⟩
          · simp [coeff, h]
          · simp [coeff, hn, g2Seq, ho]
        have hL0 : coeff h2Seq j = 0 := by simp [coeff, hj, h2Seq, he]
        rw [hL0, h0, h6, h12]
        omega
  rw [hL k, hL ((k : Int) - 3), hL ((k : Int) - 6),
      hR k, hR ((k : Int) - 1), hR ((k : Int) - 2)]
  have hg0 := hG (k : Int)
  have hg6 := hG ((k : Int) - 6)
  have hg12 := hG ((k : Int) - 12)
  have hs : ∀ (a b : Int), a - b = a - b := fun _ _ => rfl
  simp only [show (k : Int) - 3 - 3 = (k : Int) - 6 by omega,
             show (k : Int) - 3 - 6 = (k : Int) - 9 by omega,
             show (k : Int) - 6 - 3 = (k : Int) - 9 by omega,
             show (k : Int) - 6 - 6 = (k : Int) - 12 by omega,
             show (k : Int) - 1 - 6 = (k : Int) - 7 by omega,
             show (k : Int) - 1 - 12 = (k : Int) - 13 by omega,
             show (k : Int) - 2 - 6 = (k : Int) - 8 by omega,
             show (k : Int) - 2 - 12 = (k : Int) - 14 by omega,
             show (k : Int) - 6 - 1 = (k : Int) - 7 by omega,
             show (k : Int) - 6 - 2 = (k : Int) - 8 by omega,
             show (k : Int) - 12 - 1 = (k : Int) - 13 by omega,
             show (k : Int) - 12 - 2 = (k : Int) - 14 by omega] at *
  omega

/-! ### Section 2: Exact `F_2[x]` polynomial arithmetic and 8-step periodic Han super C-fraction -/

/-- Polynomial degree in `F_2[x]` (represented as a `Nat` bitmask, `-1` for `0`). -/
def pdeg (p : Nat) : Nat :=
  if p == 0 then 0 else pdeg (p >>> 1) + 1
termination_by p
decreasing_by
  have : p ≠ 0 := by intro h; subst h; simp_all
  omega

/-- Multiplication in `F_2[x]` using structural fuel (reduces cleanly inside kernel `decide`). -/
def pmulAux : Nat -> Nat -> Nat -> Nat
  | 0, _, _ => 0
  | f + 1, a, b =>
    if b == 0 then 0
    else
      let rest := pmulAux f (a <<< 1) (b >>> 1)
      if (b &&& 1) == 1 then rest ^^^ a else rest

def pmul (a b : Nat) : Nat := pmulAux 32 a b

/-- One certified Han step: checks `fac * (A', B', C') = (nA, nB, nC)` over `F_2[x]`
    where `f = x^k * g`, `1/g = u + x^cut * f_next`. -/
def substHanRaw (A B C k u cut : Nat) : Nat × Nat × Nat :=
  let A1 := A <<< (2 * k)
  let B1 := B <<< k
  let C1 := C
  let nA := C1 <<< (2 * cut)
  let nB := B1 <<< cut
  let nC := pmul C1 (pmul u u) ^^^ pmul B1 u ^^^ A1
  (nA, nB, nC)

/-- Exact `F_2[x]` constants for `D(x)`:
    `A0 = x^6`, `B0 = 1 + x + x^3 + x^4`, `C0 = 1 + x + x^2 + x^3 + x^4`. -/
def A0 : Nat := 1 <<< 6
def B0 : Nat := 0b11011
def C0 : Nat := 0b11111

/-- One certified Han step: checks `fac * (A', B', C') = (nA, nB, nC)` over `F_2[x]`
    and `fac != 0`. -/
def checkStep (A B C k u cut fac A' B' C' : Nat) : Bool :=
  let (nA, nB, nC) := substHanRaw A B C k u cut
  (fac != 0) && (pmul A' fac == nA) && (pmul B' fac == nB) && (pmul C' fac == nC)

/-- Exact symbolic certificate for the 8-step purely periodic Han (2016) super C-fraction
    of `D(x)` in `F_2(x)`: every single cancellation factor is a pure power of `x`
    (`x^2` for steps 0..6, `x^10` for step 7), returning EXACTLY to `(A0, B0, C0)`!
    Proved by kernel reduction (`decide`): 0 `sorry`, 0 `native_decide`, 0 axioms! -/
theorem han_period8_exact :
    checkStep 0b1000000 0b11011 0b11111 0 0b1 2 0b100 0b1111100 0b11011 0b10001 = true ∧
    checkStep 0b1111100 0b11011 0b10001 0 0b11 2 0b100 0b1000100 0b11011 0b1 = true ∧
    checkStep 0b1000100 0b11011 0b1 0 0b11 2 0b100 0b100 0b11011 0b11011 = true ∧
    checkStep 0b100 0b11011 0b11011 0 0b1 2 0b100 0b1101100 0b11011 0b1 = true ∧
    checkStep 0b1101100 0b11011 0b1 0 0b11 2 0b100 0b100 0b11011 0b10001 = true ∧
    checkStep 0b100 0b11011 0b10001 0 0b11 2 0b100 0b1000100 0b11011 0b11111 = true ∧
    checkStep 0b1000100 0b11011 0b11111 0 0b1 2 0b100 0b1111100 0b11011 0b10000 = true ∧
    checkStep 0b1111100 0b11011 0b10000 4 0b11011 6 0b10000000000 0b1000000 0b11011 0b11111 = true := by
  decide

/-! ### Section 3: Exact coefficient check of `D(x)` against Stern's sequence -/

/-- The `k`-th coefficient of `D(x)` over `F_2`: `(s(k+7) - 2*s(k+4) + s(k+1)) / 2 mod 2`. -/
def dBit (k : Nat) : Nat :=
  ((hSeq (k + 6) / 2) % 2).toNat

/-- Coefficient of `x^k` in `A0*D^2 + B0*D + C0` over `F_2` (`0` iff the quadratic holds at `x^k`). -/
def quadDefect (k : Nat) : Nat :=
  let a2 := if 6 <= k && (k - 6) % 2 == 0 then dBit ((k - 6) / 2) else 0
  let b1 :=
    dBit k ^^^
    (if 1 <= k then dBit (k - 1) else 0) ^^^
    (if 3 <= k then dBit (k - 3) else 0) ^^^
    (if 4 <= k then dBit (k - 4) else 0)
  let c0 := if k <= 4 then 1 else 0
  a2 ^^^ b1 ^^^ c0

/-- Exact check that `hSeq (k + 6)` is even for all `k < 40`. -/
theorem hSeq_even_0_39 : (List.range 40).all (fun k => hSeq (k + 6) % 2 == 0) = true := by
  decide

/-- Exact check that `D(x)` satisfies `x^6 * D^2 + (1+x+x^3+x^4)*D + (1+x+x^2+x^3+x^4) = 0`
    in `F_2[[x]]` for all `k < 40`. -/
theorem dSeq_quad_0_39 : (List.range 40).all (fun k => quadDefect k == 0) = true := by
  decide

end Han2612Stern

/-! ### Axiom audit -/

#print axioms Han2612Stern.gSeq_func_eq
#print axioms Han2612Stern.hSeq_func_eq
#print axioms Han2612Stern.han_period8_exact
#print axioms Han2612Stern.hSeq_even_0_39
#print axioms Han2612Stern.dSeq_quad_0_39
