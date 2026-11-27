import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

/-! Partial results for `L-goldbach-binary-shift-exception-union`.

`missed_polylog` is unconditional. It applies the research desk's checked
Estermann estimate to each translated exceptional set. The module comes from
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ea18e91132d2e4c9549b41fbed6c4138bc94688b/lean/Conjectures/Goldbach/EstermannAlmostAllPolylog.lean

`binaryShift_from_pintz` gives the frozen conclusion conditional on the
eventual exceptional-set estimate in Theorem 1 of J. Pintz (2018),
https://arxiv.org/abs/1804.09084. The analytic estimate remains an explicit
hypothesis in this file.
-/

namespace GoldbachBinaryShift

def reps (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

theorem reps_pos_iff (m : ℕ) :
    0 < reps m ↔ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m := by
  rw [reps, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hpRange, hpPrime, hqPrime⟩ := Finset.mem_filter.mp hp
    have hpBound := Finset.mem_range.mp hpRange
    exact ⟨p, m - p, hpPrime, hqPrime, by omega⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp, by simpa using hq⟩⟩

def exceptions (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 4 Y).filter (fun m => Even m ∧ reps m = 0)

def missed (X : ℕ) : Finset ℕ :=
  (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
    0 < ((Finset.Icc 1 (Nat.log 2 X / 2)).filter (fun e => reps (n - 2 ^ e) = 0)).card)

/-- Add the shift back to the exceptional even integer and count all possible preimages. -/
theorem count_missed (X : ℕ) (hX : 8 ≤ X) :
    (missed X).card ≤ (Nat.log 2 X / 2) * (exceptions (2 * X)).card := by
  let shifts := Finset.Icc 1 (Nat.log 2 X / 2)
  let pairs := shifts ×ˢ exceptions (2 * X)
  have covered : missed X ⊆ pairs.image (fun em : ℕ × ℕ => em.2 + 2 ^ em.1) := by
    intro n hn
    obtain ⟨hnI, hnEven, hf⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hnI
    obtain ⟨e, he⟩ := Finset.card_pos.mp hf
    obtain ⟨heI, hz⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, heL⟩ := Finset.mem_Icc.mp heI
    have heS : e + 1 ≤ Nat.log 2 X := by omega
    have hpow : 2 ^ e * 2 ≤ X := by
      rw [← pow_succ]
      exact Nat.pow_le_of_le_log (by omega) heS
    have heEven : Even ((2 : ℕ) ^ e) := even_two.pow_of_ne_zero (by omega)
    have hmEven : Even (n - 2 ^ e) := by
      rcases hnEven with ⟨k, hk⟩
      rcases heEven with ⟨j, hj⟩
      exact ⟨k - j, by omega⟩
    have hm : n - 2 ^ e ∈ exceptions (2 * X) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmEven, hz⟩
    exact Finset.mem_image.mpr ⟨(e, n - 2 ^ e), Finset.mem_product.mpr ⟨heI, hm⟩, by
      change n - 2 ^ e + 2 ^ e = n
      omega⟩
  calc
    (missed X).card ≤ (pairs.image (fun em : ℕ × ℕ => em.2 + 2 ^ em.1)).card :=
      Finset.card_le_card covered
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs, shifts]

/-- The single allowed shift `e = 1` sends every ordinary exception in the
interior of the block to a distinct missed target in the same block. -/
theorem unshifted_block_le (X : ℕ) (hX : 8 ≤ X) :
    ((Finset.Ico X (2 * X - 2)).filter (fun m => Even m ∧ reps m = 0)).card ≤
      (missed X).card := by
  apply Finset.card_le_card_of_injOn (fun m => m + 2)
  · intro m hm
    obtain ⟨hmI, he, hz⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hmI
    have hlog : 2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by omega)
    change m + 2 ∈ missed X
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, he.add even_two, ?_⟩
    apply Finset.card_pos.mpr
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by simpa using hz⟩⟩
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab

private theorem linear_le_two_pow (t : ℕ) (ht : 8 ≤ t) : 25 * (t + 1) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

private theorem log_pow_le (X : ℕ) (hX : 2 ^ 200 ≤ X) :
    (Nat.log 2 X / 2) ^ 25 ≤ X := by
  let k := Nat.log 2 X
  have hk : 200 ≤ k := Nat.le_log_of_pow_le (by decide) hX
  have hblock := linear_le_two_pow (k / 25) (by omega)
  have hsmall : k / 2 ≤ 2 ^ (k / 25) := by omega
  calc
    (k / 2) ^ 25 ≤ (2 ^ (k / 25)) ^ 25 := Nat.pow_le_pow_left hsmall 25
    _ = 2 ^ ((k / 25) * 25) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ X := Nat.pow_log_le_self 2 (by omega)

private theorem exceptions_as_range (Y : ℕ) :
    exceptions Y = (Finset.range (Y + 1)).filter (fun m => 4 ≤ m ∧ Even m ∧ reps m = 0) := by
  ext m
  simp only [exceptions, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨hm, hy⟩, he, hz⟩
    exact ⟨by omega, hm, he, hz⟩
  · rintro ⟨hy, hm, he, hz⟩
    exact ⟨⟨hm, by omega⟩, he, hz⟩

/-- Unconditionally, all the binary shifts work at all but
`O_A(X / (log X)^A)` even targets. The sole analytic input to this theorem
is the research desk's checked form of Estermann's theorem. -/
theorem missed_polylog (A : ℝ) (hA : 0 < A) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((missed X).card : ℝ) ≤
      (2 / Real.log 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-A) := by
  obtain ⟨Y₀, hY₀⟩ := Conjectures.Goldbach.EstermannAlmostAllPolylog.1 (A + 1) (by linarith)
  refine ⟨max 8 Y₀, ?_⟩
  intro X hX
  have h8 : 8 ≤ X := le_trans (le_max_left _ _) hX
  have hstart : Y₀ ≤ X := le_trans (le_max_right _ _) hX
  let Y : ℕ := 2 * X
  have hXY : (X : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show X ≤ Y by dsimp [Y]; omega)
  have hpos : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogX := Real.log_pos hpos
  have hlogY := Real.log_pos (lt_of_lt_of_le hpos hXY)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogXY := Real.log_le_log (by linarith : 0 < (X : ℝ)) hXY
  have hexc : ((exceptions Y).card : ℝ) ≤ (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A + 1)) := by
    rw [exceptions_as_range]
    exact hY₀ Y (by dsimp [Y]; omega)
  have hL : ((Nat.log 2 X / 2 : ℕ) : ℝ) ≤ Real.log (Y : ℝ) / Real.log 2 := calc
    _ ≤ ((Nat.log 2 X : ℕ) : ℝ) := by exact_mod_cast Nat.div_le_self (Nat.log 2 X) 2
    _ ≤ Real.log (X : ℝ) / Real.log 2 := by simpa [Real.logb] using Real.natLog_le_logb X 2
    _ ≤ _ := div_le_div_of_nonneg_right hlogXY hlog2.le
  have hcancel : Real.log (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A + 1)) =
      (Real.log (Y : ℝ)) ^ (-A) := by
    nth_rw 1 [← Real.rpow_one (Real.log (Y : ℝ))]
    rw [← Real.rpow_add hlogY]
    congr 1
    ring
  calc
    ((missed X).card : ℝ) ≤ ((Nat.log 2 X / 2 : ℕ) : ℝ) * ((exceptions Y).card : ℝ) := by
      exact_mod_cast count_missed X h8
    _ ≤ (Real.log (Y : ℝ) / Real.log 2) * ((Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(A + 1))) :=
      mul_le_mul hL hexc (by positivity) (div_nonneg hlogY.le hlog2.le)
    _ = (2 / Real.log 2) * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-A) := by
      rw [← hcancel, show (Y : ℝ) = 2 * (X : ℝ) by simp [Y]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlogX hlogXY (by linarith))
      (by positivity)

/-- Pintz's bound in integer powers implies the exact frozen conclusion, including
the leading constant one. The parameter `pintz` is the outstanding analytic input. -/
theorem binaryShift_from_pintz
    (pintz : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, (exceptions Y).card ^ 25 ≤ Y ^ 18) :
    let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
    ∃ X₀ : ℕ, ∀ X ≥ X₀, let L := Nat.log 2 X / 2
      let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ 0 < ((Finset.Icc 1 L).filter (fun e => G (n-2^e)=0)).card)
      E.card^5 ≤ X^4 := by
  obtain ⟨Y₀, hY⟩ := pintz
  refine ⟨max Y₀ (2 ^ 200), ?_⟩
  intro X hX
  change (missed X).card ^ 5 ≤ X ^ 4
  have hbig : 2 ^ 200 ≤ X := le_trans (le_max_right _ _) hX
  have hY₀ : Y₀ ≤ X := le_trans (le_max_left _ _) hX
  have h18 : 2 ^ 18 ≤ X := (by decide : (2 : ℕ) ^ 18 ≤ 2 ^ 200).trans hbig
  have h25 : (missed X).card ^ 25 ≤ X ^ 20 := calc
    (missed X).card ^ 25 ≤ ((Nat.log 2 X / 2) * (exceptions (2 * X)).card) ^ 25 :=
      Nat.pow_le_pow_left (count_missed X (by omega)) _
    _ = (Nat.log 2 X / 2) ^ 25 * (exceptions (2 * X)).card ^ 25 := mul_pow _ _ _
    _ ≤ X * (2 * X) ^ 18 := Nat.mul_le_mul (log_pow_le X hbig) (hY (2 * X) (by omega))
    _ = (2 ^ 18) * X ^ 19 := by ring
    _ ≤ X * X ^ 19 := Nat.mul_le_mul_right _ h18
    _ = X ^ 20 := by ring
  have h5 : ((missed X).card ^ 5) ^ 5 ≤ (X ^ 4) ^ 5 := by
    simpa only [← pow_mul] using h25
  exact (Nat.pow_le_pow_iff_left (by decide : (5 : ℕ) ≠ 0)).mp h5

/-- Convert the customary real-exponent form of Pintz's upper bound into
the natural-number power inequality used in `binaryShift_from_pintz`. -/
theorem pintz_integer_form
    (h : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ((exceptions Y).card : ℝ) ≤ (Y : ℝ) ^ (18 / 25 : ℝ)) :
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, (exceptions Y).card ^ 25 ≤ Y ^ 18 := by
  obtain ⟨Y₀, hY₀⟩ := h
  refine ⟨Y₀, ?_⟩
  intro Y hY
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ((exceptions Y).card : ℝ)) (hY₀ Y hY) 25
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Y),
    show (18 / 25 : ℝ) * (25 : ℕ) = (18 : ℕ) by norm_num,
    Real.rpow_natCast] at hpow
  exact_mod_cast hpow

end GoldbachBinaryShift
