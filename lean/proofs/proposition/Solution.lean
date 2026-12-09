-- trureturing-ref: 150fa8326d7ceb83d193426db10090878718f520
import Target
import D5.S3.Combinatorics.MotzkinHankel.CiglerMotzkinColumn

open Polynomial Finset
open D5.S3.Combinatorics.MotzkinHankel
open CiglerMotzkinColumnDefs CiglerMotzkinHankelDefs CiglerMotzkinHankelOrthogonal

private noncomputable def rootScale : ℤ → Cigler31.Coeff := LaurentPolynomial.T

private theorem rootScale_add (a b : ℤ) : rootScale (a + b) = rootScale a * rootScale b :=
  LaurentPolynomial.T_add a b

private theorem rootScale_pow (a : ℤ) (n : ℕ) : rootScale a ^ n = rootScale ((n : ℤ) * a) :=
  LaurentPolynomial.T_pow a n

private noncomputable def doubleExp : ℤ →+ ℤ where
  toFun a := 2 * a
  map_zero' := by simp
  map_add' a b := by ring

/-- Send s to u² and hold t fixed, using the same Laurent polynomial type in u. -/
private noncomputable def evenMap : Cigler31.Coeff →+* Cigler31.Coeff :=
  AddMonoidAlgebra.mapDomainRingHom _ doubleExp

private theorem evenMap_injective : Function.Injective evenMap :=
  AddMonoidAlgebra.mapDomain_injective (f := doubleExp) (by
    intro a b h
    change 2 * a = 2 * b at h
    omega)

private theorem evenMap_downPower (a : ℤ) : evenMap (Cigler31.downPower a) = rootScale (2 * a) := by
  change AddMonoidAlgebra.mapDomain doubleExp (.single a 1) = .single (2 * a) 1
  simp only [AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem evenMap_horizontal : evenMap Cigler31.horizontal = Cigler31.horizontal := by
  change AddMonoidAlgebra.mapDomain doubleExp (.single 0 X) = .single 0 X
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

/-- Substitute t/u for the horizontal weight in the unit-down-weight theorem. -/
private noncomputable def rescaleWeight : ℤ[X] →+* Cigler31.Coeff :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (rootScale (-1) * Cigler31.horizontal)

private theorem rescaleWeight_X : rescaleWeight X = rootScale (-1) * Cigler31.horizontal := by
  simp [rescaleWeight]

private theorem rescaleWeight_injective : Function.Injective rescaleWeight := by
  let back : Cigler31.Coeff →+* ℤ[X] := LaurentPolynomial.eval₂ (RingHom.id _) 1
  have recover : back.comp rescaleWeight = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp [rescaleWeight_X, back, rootScale, Cigler31.horizontal]
  intro a b h
  have same : (back.comp rescaleWeight) a = (back.comp rescaleWeight) b := congrArg back h
  simpa only [recover, RingHom.id_apply] using same

private theorem t_image : specialize tVar = (X : ℤ[X]) := by simp [specialize, tVar]
private theorem s_image : specialize sVar = (X : ℤ[X]) := by simp [specialize, sVar]

private theorem weighted_recurrence_algebra {A : Type} [CommRing A]
    (a b c t p q e f g h : A) (h₁ : h * p = f) (h₂ : q * g = h) :
    e * a + t * (f * b) + q * (g * c) =
      e * a + h * (p * t * b + c) := by
  calc
    _ = e * a + (h * p) * t * b + (q * g) * c := by rw [h₁]; ring
    _ = _ := by rw [h₂]; ring

private theorem weighted_lucas_algebra {A : Type} [CommRing A]
    (a b t p q f g h : A) (h₁ : h * p = f) (h₂ : q * g = h) :
    t * (f * a) - q * (g * b) = h * (p * t * a - b) := by
  calc
    _ = (h * p) * t * a - (q * g) * b := by rw [h₁]; ring
    _ = _ := by rw [h₂]; ring

private theorem weighted_moment (n k : ℕ) :
    evenMap (Cigler31.motzkin n k) =
      rootScale ((n : ℤ) - k) * rescaleWeight (specialize (motzkin n k)) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Cigler31.motzkin, motzkin, rootScale]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Cigler31.motzkin, motzkin, map_add, map_mul, evenMap_horizontal,
        evenMap_downPower, ih, ite_true, s_image,
        rescaleWeight_X, zero_add, Nat.cast_zero, sub_zero, Nat.cast_succ, mul_one]
      have h₁ : rootScale ((n : ℤ) + 1) * rootScale (-1) = rootScale n := by
        rw [← rootScale_add]; congr 1; omega
      have h₂ : rootScale 2 * rootScale ((n : ℤ) - 1) = rootScale ((n : ℤ) + 1) := by
        rw [← rootScale_add]; congr 1; omega
      simpa only [mul_zero, zero_add] using
        weighted_recurrence_algebra (0 : Cigler31.Coeff)
          (rescaleWeight (specialize (motzkin n 0)))
          (rescaleWeight (specialize (motzkin n 1))) Cigler31.horizontal
          (rootScale (-1)) (rootScale 2) 0 (rootScale n) (rootScale ((n : ℤ) - 1))
          (rootScale ((n : ℤ) + 1)) h₁ h₂
    | succ k =>
      simp only [Cigler31.motzkin, motzkin, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
        map_add, map_mul, evenMap_horizontal, evenMap_downPower, ih, t_image,
        rescaleWeight_X, Nat.cast_succ, mul_one]
      have h₀ : (n : ℤ) + 1 - (k + 1) = n - k := by omega
      rw [h₀]
      have h₁ : rootScale ((n : ℤ) - k) * rootScale (-1) = rootScale ((n : ℤ) - (k + 1)) := by
        rw [← rootScale_add]; congr 1; omega
      have h₂ : rootScale 2 * rootScale ((n : ℤ) - (k + 1 + 1)) = rootScale ((n : ℤ) - k) := by
        rw [← rootScale_add]; congr 1; omega
      have h := weighted_recurrence_algebra
        (rescaleWeight (specialize (motzkin n k)))
        (rescaleWeight (specialize (motzkin n (k + 1))))
        (rescaleWeight (specialize (motzkin n (k + 2)))) Cigler31.horizontal
        (rootScale (-1)) (rootScale 2) (rootScale ((n : ℤ) - k)) _ _ _ h₁ h₂
      have hright := mul_add
        (rootScale ((n : ℤ) - k)) (rescaleWeight (specialize (motzkin n k)))
        (rootScale (-1) * Cigler31.horizontal *
          rescaleWeight (specialize (motzkin n (k + 1))) +
          rescaleWeight (specialize (motzkin n (k + 2))))
      simpa only [add_assoc] using h.trans hright.symm

private theorem sum_indices (n : ℕ) : (∑ i : Fin n, (i.val : ℤ)) = (n.choose 2 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add]
    change (n.choose 2 : ℤ) + n = n + (n.choose 2 : ℤ)
    exact add_comm _ _

private theorem prod_rootScale {ι : Type} (z : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ z, rootScale (f i)) = rootScale (∑ i ∈ z, f i) := by
  classical
  induction z using Finset.induction_on with
  | empty => simp [rootScale]
  | insert i z hi ih => simp [hi, ih, rootScale_add]

/-- Row and column powers cancel the normalization s^(n choose 2). -/
private theorem weighted_hankel (k m n : ℕ) :
    evenMap (Cigler31.normalized k m n) =
      rootScale ((m : ℤ) - k) ^ n * rescaleWeight (columnHankel k m n) := by
  classical
  let M : Matrix (Fin n) (Fin n) Cigler31.Coeff :=
    Matrix.of fun i j => rescaleWeight (specialize (motzkin (m + i.val + j.val) k))
  let row (i : Fin n) := rootScale ((m : ℤ) - k + i.val)
  let col (j : Fin n) := rootScale j.val
  have det_map : rescaleWeight (columnHankel k m n) = M.det := by
    rw [columnHankel, rescaleWeight.map_det]
    rfl
  have entry (i j : Fin n) :
      evenMap (Cigler31.motzkin (m + i.val + j.val) k) = row i * (col j * M i j) := by
    rw [weighted_moment]
    simp only [row, col, M, Matrix.of_apply, Nat.cast_add, ← mul_assoc, ← rootScale_add]
    congr 2
    omega
  have row_sum : (∑ i : Fin n, ((m : ℤ) - k + i.val)) =
      (n : ℤ) * ((m : ℤ) - k) + (n.choose 2 : ℕ) := by
    rw [sum_add_distrib, sum_indices]
    simp [mul_sub]
  let Mcol := Matrix.of fun i j => col j * M i j
  have scaled_matrix :
      evenMap.mapMatrix (Matrix.of fun i j : Fin n =>
        Cigler31.motzkin (m + i.val + j.val) k) =
      Matrix.of (fun i j => row i * Mcol i j) := by
    exact Matrix.ext (fun i j => entry i j)
  have row_det := Matrix.det_mul_column row Mcol
  have col_det : Mcol.det = (∏ j, col j) * M.det := Matrix.det_mul_row col M
  have scale_row : (∏ i, row i) =
      rootScale ((n : ℤ) * ((m : ℤ) - k) + (n.choose 2 : ℕ)) := by
    dsimp only [row]
    rw [prod_rootScale, row_sum]
  have scale_col : (∏ i, col i) = rootScale (n.choose 2 : ℕ) := by
    dsimp only [col]
    rw [prod_rootScale, sum_indices]
  have normalize :
      rootScale (2 * -((n.choose 2 : ℕ) : ℤ)) *
        (rootScale ((n : ℤ) * ((m : ℤ) - k) + (n.choose 2 : ℕ)) *
          (rootScale (n.choose 2 : ℕ) * M.det)) =
      rootScale ((n : ℤ) * ((m : ℤ) - k)) * M.det := by
    simp only [← mul_assoc, ← rootScale_add]
    have exp : 2 * -((n.choose 2 : ℕ) : ℤ) +
        ((n : ℤ) * ((m : ℤ) - k) + (n.choose 2 : ℕ) +
          (n.choose 2 : ℕ)) = (n : ℤ) * ((m : ℤ) - k) := by omega
    rw [exp]
  simp only [Cigler31.normalized, map_mul, evenMap_downPower, evenMap.map_det,
    scaled_matrix, row_det, col_det, scale_row, scale_col, det_map, rootScale_pow, normalize]

private theorem weighted_lucas (r : ℕ) :
    evenMap (Cigler31.lucas r) = rootScale r * rescaleWeight (specialize (lucas r)) := by
  induction r using Nat.twoStepInduction with
  | zero => simp [Cigler31.lucas, lucas, rootScale, map_ofNat]
  | one =>
    simp only [Cigler31.lucas, lucas, evenMap_horizontal, t_image, rescaleWeight_X]
    rw [← mul_assoc, ← rootScale_add]
    simp [rootScale]
  | more r hr hr1 =>
    simp only [Cigler31.lucas, lucas, map_sub, map_mul, evenMap_horizontal, evenMap_downPower,
      t_image, hr, hr1, rescaleWeight_X, Nat.cast_add, Nat.cast_one, mul_one]
    have h₁ : rootScale ((r : ℤ) + 2) * rootScale (-1) = rootScale ((r : ℤ) + 1) := by
      rw [← rootScale_add]; congr 1; omega
    have h₂ : rootScale 2 * rootScale r = rootScale ((r : ℤ) + 2) := by
      rw [← rootScale_add]; congr 1; omega
    exact weighted_lucas_algebra _ _ _ _ _ _ _ _ h₁ h₂

private theorem coefficient_C_rescale (a c : Cigler31.Coeff) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp

private theorem twice_choose (k : ℕ) : 2 * ((k + 1).choose 2 : ℤ) = (k : ℤ) * (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step : (k + 1 + 1).choose 2 = (k + 1) + (k + 1).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (k + 1) 1
    change 2 * ((k + 1 + 1).choose 2 : ℤ) = _
    rw [step]
    push_cast
    linear_combination ih

private theorem weighted_factor (k m j : ℕ) (hj : 2 * j ≤ m) :
    PowerSeries.map evenMap
      (Cigler31.factor k ((k + 1) * (m - 2 * j))
        (C (Cigler31.downPower (j : ℤ)) * X) : PowerSeries Cigler31.Coeff) =
    PowerSeries.rescale (rootScale ((m : ℤ) - k)) (PowerSeries.map rescaleWeight
      (columnFactor k ((k + 1) * (m - 2 * j)) : PowerSeries ℤ[X])) := by
  let r := (k + 1) * (m - 2 * j)
  have cast_r : (r : ℤ) = (k + 1 : ℤ) * ((m : ℤ) - 2 * j) := by
    dsimp only [r]
    push_cast [Nat.cast_sub hj]
    rfl
  have exp_linear :
      2 * -(((k + 1).choose 2 : ℕ) : ℤ) + (r : ℤ) + (k + 1 : ℤ) * (2 * j) =
        (k + 1 : ℤ) * ((m : ℤ) - k) := by
    rw [cast_r]
    linear_combination -(twice_choose k)
  have exp_quad :
      2 * ((r : ℤ) - (k : ℤ) * (k + 1)) + (2 * (k + 1) : ℤ) * (2 * j) =
        (2 * (k + 1) : ℤ) * ((m : ℤ) - k) := by rw [cast_r]; ring
  change PowerSeries.map evenMap (Cigler31.factor k r _ : PowerSeries Cigler31.Coeff) =
    PowerSeries.rescale (rootScale ((m : ℤ) - k))
      (PowerSeries.map rescaleWeight (columnFactor k r : PowerSeries ℤ[X]))
  let psC := PowerSeries.C (R := Cigler31.Coeff)
  let w := rootScale (2 * (j : ℤ))
  let z := rootScale ((m : ℤ) - k)
  let c := rootScale (2 * -(((k + 1).choose 2 : ℕ) : ℤ))
  let b := rescaleWeight (specialize (lucas r))
  have term_scale (q : ℕ) (f : Cigler31.Coeff) :
      psC f * (psC w * PowerSeries.X) ^ q =
      psC (f * w ^ q) * PowerSeries.X ^ q := by
    rw [mul_pow, ← psC.map_pow, ← mul_assoc, ← psC.map_mul]
  have scale_X (q : ℕ) : (psC z * PowerSeries.X) ^ q =
      psC (z ^ q) * PowerSeries.X ^ q := by rw [mul_pow, psC.map_pow]
  have linear_pos : c * rootScale r * w ^ (k + 1) = z ^ (k + 1) := by
    dsimp only [c, w, z]
    rw [rootScale_pow, rootScale_pow, ← rootScale_add, ← rootScale_add]
    push_cast
    rw [exp_linear]
  have quad : rootScale (2 * ((r : ℤ) - (k : ℤ) * (k + 1))) *
      w ^ (2 * (k + 1)) = z ^ (2 * (k + 1)) := by
    dsimp only [w, z]
    rw [rootScale_pow, rootScale_pow, ← rootScale_add]
    push_cast
    rw [exp_quad]
  let e := (-1 : PowerSeries Cigler31.Coeff) ^ (k + 1).choose 2
  by_cases hr : r = 0
  · have linear_zero : c * w ^ (k + 1) = z ^ (k + 1) := by
      have h : rootScale r = 1 := by simp [hr, rootScale]
      simpa only [h, mul_one] using linear_pos
    have term : psC c * (psC w * PowerSeries.X) ^ (k + 1) =
        (psC z * PowerSeries.X) ^ (k + 1) := by
      rw [term_scale (k + 1), linear_zero, ← scale_X (k + 1)]
    have version := calc
      (e * psC c) * (psC w * PowerSeries.X) ^ (k + 1) =
          e * (psC c * (psC w * PowerSeries.X) ^ (k + 1)) := mul_assoc _ _ _
      _ = e * (psC z * PowerSeries.X) ^ (k + 1) := congrArg (e * ·) term
    simp only [Cigler31.factor, columnFactor, hr, ite_true, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_sub, map_one,
      map_mul, map_pow, map_neg, PowerSeries.map_C, PowerSeries.map_X, evenMap_downPower,
      PowerSeries.rescale_X, Polynomial.coe_neg]
    exact congrArg (1 - ·) version
  · let d := rootScale (2 * ((r : ℤ) - (k : ℤ) * (k + 1)))
    have pos_ps_term :
        (psC c * (psC (rootScale r) * psC b)) * (psC w * PowerSeries.X) ^ (k + 1) =
        psC b * (psC z * PowerSeries.X) ^ (k + 1) := by
      have reorder : c * (rootScale r * b) * w ^ (k + 1) =
          b * (c * rootScale r * w ^ (k + 1)) := by ac_rfl
      rw [← psC.map_mul (rootScale r) b, ← psC.map_mul c, term_scale, reorder,
        linear_pos, psC.map_mul b, mul_assoc (psC b), ← scale_X (k + 1)]
    have version := calc
      ((e * psC c) * (psC (rootScale r) * psC b)) * (psC w * PowerSeries.X) ^ (k + 1) =
          e * ((psC c * (psC (rootScale r) * psC b)) *
            (psC w * PowerSeries.X) ^ (k + 1)) := by simp only [mul_assoc]
      _ = e * (psC b * (psC z * PowerSeries.X) ^ (k + 1)) := congrArg (e * ·) pos_ps_term
      _ = (e * psC b) * (psC z * PowerSeries.X) ^ (k + 1) := (mul_assoc _ _ _).symm
    have quad_ps : psC d * (psC w * PowerSeries.X) ^ (2 * (k + 1)) =
        (psC z * PowerSeries.X) ^ (2 * (k + 1)) := by
      exact (term_scale (2 * (k + 1)) d).trans
        ((congrArg (fun a => psC a * PowerSeries.X ^ (2 * (k + 1))) quad).trans (scale_X _).symm)
    simp only [Cigler31.factor, columnFactor, hr, ite_false, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_add,
      map_sub, map_one, map_mul, map_pow, map_neg, map_add, PowerSeries.map_C, PowerSeries.map_X,
      evenMap_downPower, weighted_lucas, coefficient_C_rescale, PowerSeries.rescale_X, Polynomial.coe_neg]
    exact congrArg₂ (fun a b : PowerSeries Cigler31.Coeff => 1 - a + b) version quad_ps

private theorem column_moment_of_lt (n k : ℕ) (h : n < k) :
    specialize (motzkin n k) = 0 := by
  induction n generalizing k with
  | zero => simp [motzkin, show k ≠ 0 by omega]
  | succ n ih =>
    simp [motzkin, show k ≠ 0 by omega, ih (k - 1) (by omega), ih k (by omega),
      ih (k + 1) (by omega)]

-- The zero-shift argument follows the Lean4Human proof prepared for Cigler's Conjecture 1.3.
/-- The zero-shift determinants repeat after k + 1 up to the sign of (1.26). -/
private theorem column_zero_shift_period (k n : ℕ) :
    columnHankel k 0 (n + (k + 1)) = (-1) ^ (k + 1).choose 2 * columnHankel k 0 n := by
  classical
  obtain ⟨K, field, characteristic, phi, _, zeta, injective, _, _, primitive, _⟩ :=
    CiglerMotzkinColumnSequence.scalar_model k 0
  let := field
  let := characteristic
  let psi : Base →+* K := phi.comp specialize.toRingHom
  let node (j : ℕ) : K := phi X + zeta ^ (j + 1) + (zeta ^ (j + 1))⁻¹
  let r (j : Fin k) : K := node j.val
  let V := (Matrix.vandermonde r).det
  let p (q : ℕ) := Polynomial.map psi (orthogonal q)
  let E (q : ℕ) : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j => (p (q + i.val)).eval (r j)
  have roots := CiglerMotzkinColumnDenominator.fixed_roots phi k zeta primitive
  have V_ne : V ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr roots.1
  have eval_period (q : ℕ) (j : Fin k) :
      (p (q + (k + 1))).eval (r j) = (-1 : K) ^ (j.val + 1) * (p q).eval (r j) := by
    let u : K := zeta ^ (j.val + 1)
    have u_ne : u ≠ 0 := pow_ne_zero _ (primitive.ne_zero (by omega))
    have u_sub_inv : u - u⁻¹ ≠ 0 := by
      intro h
      have h_sq : u ^ 2 = 1 := by
        calc
          u ^ 2 = u * u := pow_two u
          _ = u * u⁻¹ := congrArg (u * ·) (sub_eq_zero.mp h)
          _ = 1 := mul_inv_cancel₀ u_ne
      apply primitive.pow_ne_one_of_pos_of_lt
        (by omega : (j.val + 1) * 2 ≠ 0) (by omega)
      simpa only [u, pow_mul] using h_sq
    have power : u ^ (k + 1) = (-1 : K) ^ (j.val + 1) := roots.2.1 j
    have inv_power : u⁻¹ ^ (k + 1) = (-1 : K) ^ (j.val + 1) := by
      rw [inv_pow, power, ← inv_pow, inv_neg, inv_one]
    apply mul_left_cancel₀ u_sub_inv
    rw [mul_left_comm (u - u⁻¹)]
    simp only [show ∀ s : ℕ, (u - u⁻¹) * (p s).eval (r j) =
      u ^ (s + 1) - u⁻¹ ^ (s + 1) from roots.2.2.1 j]
    rw [show q + (k + 1) + 1 = q + 1 + (k + 1) by omega,
      pow_add u (q + 1) (k + 1), pow_add u⁻¹ (q + 1) (k + 1), power, inv_power]
    ring
  have det_period : (E (n + (k + 1))).det = (-1 : K) ^ (k + 1).choose 2 * (E n).det := by
    have matrix : E (n + (k + 1)) =
        Matrix.of fun i j => (-1 : K) ^ (j.val + 1) * E n i j := by
      ext i j
      exact (congrArg (fun q : ℕ => (p q).eval (r j))
        (by omega : n + (k + 1) + i.val = n + i.val + (k + 1))).trans
          (eval_period (n + i.val) j)
    have sum_indices (l : ℕ) : (∑ j : Fin l, (j.val + 1)) = (l + 1).choose 2 := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ih]
        change (l + 1).choose 2 + (l + 1) = (l + 1 + 1).choose 2
        rw [show (l + 1 + 1).choose 2 = (l + 1).choose 1 + (l + 1).choose 2 from
          Nat.choose_succ_succ (l + 1) 1, Nat.choose_one_right, Nat.add_comm]
    rw [matrix, Matrix.det_mul_row, prod_pow_eq_pow_sum, sum_indices]
  have evaluation_det (q : ℕ) :
      (E q).det = V *
        (Matrix.of fun i j : Fin k => ((p (q + i.val)) %ₘ p k).coeff j.val).det := by
    have mixed := roots.2.2.2.2 0 (fun i => p (q + i.val)) (Fin.elim0 : Fin 0 → K)
    simp only [Nat.choose_zero_succ, Nat.not_lt_zero, ↓reduceDIte,
      Nat.sub_zero, pow_zero, one_mul, mul_one, prod_const_one,
      PowerSeries.coeff_zero_eq_constantCoeff, RingHom.map_det,
      RingHom.mapMatrix_apply] at mixed
    let entry (i j : ℕ) := (p (q + i)).eval (node j)
    let remainder (i j : ℕ) := ((p (q + i)) %ₘ p k).coeff j
    have entries : Matrix.map
        (Matrix.of fun i j : Fin (0 + k) => PowerSeries.C (entry i.val j.val))
        PowerSeries.constantCoeff = Matrix.of (fun i j => entry i.val j.val) := by
      ext i j
      simp
    rw [Matrix.det_fin_zero, one_mul] at mixed
    change (Matrix.map
        (Matrix.of fun i j : Fin (0 + k) => PowerSeries.C (entry i.val j.val))
        PowerSeries.constantCoeff).det =
      V * (Matrix.of fun i j : Fin (0 + k) => remainder i.val j.val).det at mixed
    rw [entries] at mixed
    have size_eq (a b : ℕ) (h : a = b) (f : ℕ → ℕ → K) :
        (Matrix.of fun i j : Fin a => f i.val j.val).det =
          (Matrix.of fun i j : Fin b => f i.val j.val).det := by
      subst b
      rfl
    rw [size_eq (0 + k) k (Nat.zero_add k) entry,
      size_eq (0 + k) k (Nat.zero_add k) remainder] at mixed
    exact mixed
  obtain ⟨ell, moments, ortho⟩ := CiglerMotzkinColumnTransfer.column_moments
  have transfer (q : ℕ) : V * phi (columnHankel k 0 q) =
      (-1 : K) ^ (q * k) * (E q).det := by
    have integral := CiglerMotzkinColumnDeterminant.multiplier_remainders
      orthogonal (fun t => (orthogonal_basis t).1) ell ortho (orthogonal k) k q
      (orthogonal_basis k).1
    have entries (i j : Fin q) : ell (orthogonal k * X ^ (i.val + j.val)) =
        motzkin (i.val + j.val) k := by rw [mul_comm, moments]
    simp only [entries] at integral
    have mapped := congrArg psi integral
    rw [map_mul, map_pow, map_neg, map_one, psi.map_det, psi.map_det] at mapped
    have remainder (i j : Fin k) :
        psi ((orthogonal (q + i.val) %ₘ orthogonal k).coeff j.val) =
          ((p (q + i.val)) %ₘ p k).coeff j.val := by
      rw [← coeff_map, map_modByMonic psi (orthogonal_basis k).1.monic]
    change (Matrix.of fun i j : Fin q => psi (motzkin (i.val + j.val) k)).det =
      (-1 : K) ^ (q * k) * (Matrix.of fun i j : Fin k =>
        psi ((orthogonal (q + i.val) %ₘ orthogonal k).coeff j.val)).det at mapped
    simp only [remainder] at mapped
    have hankel : phi (columnHankel k 0 q) =
        (Matrix.of fun i j : Fin q => psi (motzkin (i.val + j.val) k)).det := by
      simp only [columnHankel, phi.map_det, RingHom.mapMatrix_apply, Nat.zero_add]
      rfl
    rw [hankel, mapped, evaluation_det]
    ring
  have sign_period : (-1 : K) ^ ((n + (k + 1)) * k) = (-1 : K) ^ (n * k) := by
    have even : Even ((k + 1) * k) := by
      simpa only [Nat.mul_comm] using Nat.even_mul_succ_self k
    rw [add_mul, pow_add, even.neg_one_pow, mul_one]
  apply injective
  rw [map_mul, map_pow, map_neg, map_one]
  apply mul_left_cancel₀ V_ne
  rw [transfer, det_period, sign_period, mul_left_comm V, transfer]
  ring

private theorem column_zero_shift (k : ℕ) :
    (1 : PowerSeries ℤ[X]) =
      (columnDenominator k 0 : PowerSeries ℤ[X]) * PowerSeries.mk (columnHankel k 0) := by
  have first_zero (n : ℕ) (hn : 0 < n) (hk : n < k + 1) : columnHankel k 0 n = 0 := by
    rw [columnHankel]
    apply Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩
    intro j
    apply column_moment_of_lt
    simp only [Nat.add_zero, Nat.zero_add]
    omega
  have denominator : columnDenominator k 0 =
      1 - C ((-1 : ℤ[X]) ^ (k + 1).choose 2) * X ^ (k + 1) := by
    simp [columnDenominator, columnFactor]
  apply PowerSeries.ext
  intro n
  rw [denominator]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, sub_mul, one_mul,
    map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : k + 1 ≤ n
  · simp only [ite_eq_left hn, ite_eq_right (show n ≠ 0 by omega)]
    nth_rewrite 1 [← Nat.sub_add_cancel hn]
    rw [column_zero_shift_period, sub_self]
  · simp only [ite_eq_right hn, mul_zero, sub_zero]
    by_cases h : n = 0
    · subst n
      simp [columnHankel]
    · rw [ite_eq_right h, first_zero n (by omega) (by omega)]


private theorem weighted_denominator (k m : ℕ) :
    PowerSeries.map evenMap (Cigler31.denominator k m : PowerSeries Cigler31.Coeff) =
    PowerSeries.rescale (rootScale ((m : ℤ) - k))
      (PowerSeries.map rescaleWeight (columnDenominator k m : PowerSeries ℤ[X])) := by
  unfold Cigler31.denominator columnDenominator
  change PowerSeries.map evenMap
      ((Polynomial.coeToPowerSeries.ringHom (R := Cigler31.Coeff)) _) =
    PowerSeries.rescale _ (PowerSeries.map rescaleWeight
      ((Polynomial.coeToPowerSeries.ringHom (R := ℤ[X])) _))
  simp only [map_prod, map_pow]
  refine prod_congr rfl fun j hj => ?_
  have bound : 2 * j ≤ m := by simp only [mem_range] at hj; omega
  exact congrArg (fun p : PowerSeries Cigler31.Coeff => p ^ (1 + j * (m - j)))
    (weighted_factor k m j bound)

private theorem weighted_series (k m : ℕ) :
    PowerSeries.map evenMap (PowerSeries.mk (Cigler31.normalized k m)) =
      PowerSeries.rescale (rootScale ((m : ℤ) - k))
        (PowerSeries.map rescaleWeight (PowerSeries.mk (columnHankel k m))) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, weighted_hankel]

/-- The weighted claim is obtained by the injective substitution s = u² and rescaling x. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro k m
  let N := (m + 1).choose 3 + k * (m.choose 1 + m.choose 2 + m.choose 3)
  have unweighted : ∃ R : Polynomial ℤ[X],
      (R : PowerSeries ℤ[X]) = (columnDenominator k m : PowerSeries ℤ[X]) *
        PowerSeries.mk (columnHankel k m) ∧ R.natDegree = N := by
    cases m with
    | zero => exact ⟨1, by simpa only [Polynomial.coe_one] using column_zero_shift k, by norm_num [N, Nat.choose_eq_zero_of_lt]⟩
    | succ m => exact CiglerMotzkinColumn.result k (m + 1) (Nat.zero_lt_succ m)
  obtain ⟨R, relation, degree⟩ := unweighted
  let F : PowerSeries Cigler31.Coeff :=
    (Cigler31.denominator k m : PowerSeries Cigler31.Coeff) *
      PowerSeries.mk (Cigler31.normalized k m)
  have mapped : PowerSeries.map evenMap F =
      PowerSeries.rescale (rootScale ((m : ℤ) - k)) (PowerSeries.map rescaleWeight
        (R : PowerSeries ℤ[X])) := by
    rw [relation, map_mul, map_mul]
    simp only [map_mul, weighted_denominator, weighted_series]
  have coefficient (n : ℕ) : evenMap (PowerSeries.coeff n F) =
      rootScale ((m : ℤ) - k) ^ n * rescaleWeight (R.coeff n) := by
    rw [← PowerSeries.coeff_map, mapped, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, Polynomial.coeff_coe]
  have above (n : ℕ) (hn : N < n) : PowerSeries.coeff n F = 0 := by
    apply evenMap_injective
    simp [coefficient, coeff_eq_zero_of_natDegree_lt (degree ▸ hn)]
  have R_ne : R ≠ 0 := by
    have denom_one : PowerSeries.constantCoeff
        (columnDenominator k m : PowerSeries ℤ[X]) = 1 := by
      change (columnDenominator k m).coeff 0 = 1
      change constantCoeff (columnDenominator k m) = 1
      rw [columnDenominator, map_prod]
      apply Finset.prod_eq_one
      intro j _
      rw [map_pow]
      have one_factor : constantCoeff (columnFactor k ((k + 1) * (m - 2 * j))) = 1 := by
        unfold columnFactor
        split <;> simp [map_sub, map_add, map_mul, map_pow]
      rw [one_factor, one_pow]
    intro hz
    simp only [hz, Polynomial.coe_zero] at relation
    have h := congrArg (PowerSeries.constantCoeff (R := ℤ[X])) relation
    simp [denom_one, columnHankel, PowerSeries.constantCoeff_mk] at h
  have top : PowerSeries.coeff N F ≠ 0 := by
    have htop : R.coeff N ≠ 0 := by
      rw [← degree, coeff_natDegree]
      exact mt leadingCoeff_eq_zero.mp R_ne
    intro hz
    have scale_ne : rootScale ((m : ℤ) - k) ≠ 0 :=
      (LaurentPolynomial.isUnit_T ((m : ℤ) - k)).ne_zero
    have hmap : rescaleWeight (R.coeff N) ≠ 0 := fun hb =>
      htop (rescaleWeight_injective (by simpa using hb))
    exact (mul_ne_zero (pow_ne_zero _ scale_ne) hmap)
      (by simpa only [hz, map_zero] using (coefficient N).symm)
  let U : Polynomial Cigler31.Coeff :=
    ∑ n ∈ range (N + 1), monomial n (PowerSeries.coeff n F)
  have coeff_U (n : ℕ) : U.coeff n =
      if n < N + 1 then PowerSeries.coeff n F else 0 := by
    simp [U, finsetSum_coeff, coeff_monomial]
  refine ⟨U, ?_, ?_⟩
  · apply PowerSeries.ext
    intro n
    rw [Polynomial.coeff_coe, coeff_U]
    change (if n < N + 1 then PowerSeries.coeff n F else 0) = PowerSeries.coeff n F
    by_cases hn : n < N + 1
    · exact ite_eq_left hn
    · rw [ite_eq_right hn, above n (by omega)]
  · change U.natDegree = N
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [coeff_U, ite_eq_right (by omega)]
    · simpa only [coeff_U, ite_eq_left (Nat.lt_succ_self N)] using top
