import Target

open Polynomial PowerSeries Finset Matrix

private lemma subst_one_eq (g : PowerSeries ℝ) (hgs : PowerSeries.HasSubst g) :
    (1 : PowerSeries ℝ).subst g = 1 := by
  rw [← PowerSeries.coe_substAlgHom hgs (R := ℝ), map_one]

private lemma logOf_subst_exp (g : PowerSeries ℝ) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.logOf ((PowerSeries.exp ℝ).subst g) = g := by
  have hgs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.logOf_eq]
  have h1 : (PowerSeries.exp ℝ).subst g - 1 = (PowerSeries.exp ℝ - 1).subst g := by
    rw [PowerSeries.subst_sub hgs, subst_one_eq g hgs]
  rw [h1, ← PowerSeries.subst_comp_subst PowerSeries.HasSubst.exp_sub_one hgs]
  simp only [Function.comp_apply, PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hgs]

private lemma constantCoeff_subst_exp (g : PowerSeries ℝ) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst g) = 1 := by
  have hgs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst hgs]
  have hg0 : MvPowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.constantCoeff_eq]; exact hg
  simp only [map_pow, hg0, PowerSeries.coeff_exp]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [zero_pow hd]

private lemma deriv_subst_exp_smul_logOf (M : PowerSeries ℝ)
    (hM : PowerSeries.constantCoeff M = 1) (t : ℝ) :
    PowerSeries.derivative ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf M)) * M =
      t • ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf M) * PowerSeries.derivative M) := by
  have hlog0 : PowerSeries.constantCoeff (PowerSeries.logOf M) = 0 :=
    PowerSeries.constantCoeff_logOf hM
  have htlog0 : PowerSeries.constantCoeff (t • PowerSeries.logOf M) = 0 := by
    simp [hlog0]
  have hts : PowerSeries.HasSubst (t • PowerSeries.logOf M) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' htlog0
  have hMsub : PowerSeries.HasSubst (M - 1) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    rw [map_sub, map_one, hM, sub_self]
  have hderiv_log : PowerSeries.derivative (PowerSeries.logOf M) * M = PowerSeries.derivative M := by
    rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hMsub]
    have hmul : (PowerSeries.derivative (PowerSeries.log ℝ)).subst (M - 1) * M = 1 := by
      have h := congrArg (PowerSeries.subst (M - 1)) (PowerSeries.derivative_log_mul_one_add_X (A := ℝ))
      rw [PowerSeries.subst_mul hMsub, subst_one_eq (M - 1) hMsub,
        PowerSeries.subst_add hMsub, subst_one_eq (M - 1) hMsub, PowerSeries.subst_X hMsub] at h
      simpa using h
    have hderiv_sub : PowerSeries.derivative (M - 1) = PowerSeries.derivative M := by
      rw [map_sub, PowerSeries.derivative_one, sub_zero]
    rw [hderiv_sub]
    calc
      (PowerSeries.derivative (PowerSeries.log ℝ)).subst (M - 1) * PowerSeries.derivative M * M
          = ((PowerSeries.derivative (PowerSeries.log ℝ)).subst (M - 1) * M) * PowerSeries.derivative M := by ring
      _ = 1 * PowerSeries.derivative M := by rw [hmul]
      _ = PowerSeries.derivative M := one_mul _
  rw [PowerSeries.derivative_subst hts, PowerSeries.derivative_exp,
    PowerSeries.derivative.map_smul, mul_smul_comm, smul_mul_assoc, mul_assoc, hderiv_log]

private lemma coeff_pow_recurrence (M : PowerSeries ℝ) (hM : PowerSeries.constantCoeff M = 1)
    (t : ℝ) (n : ℕ) (hn : 0 < n) :
    let F := (PowerSeries.exp ℝ).subst (t • PowerSeries.logOf M)
    (n : ℝ) * PowerSeries.coeff n F =
      t * (∑ j ∈ Finset.range n,
        PowerSeries.coeff j F * (((n - j : ℕ) : ℝ) * PowerSeries.coeff (n - j) M)) -
      ∑ j ∈ Finset.range (n - 1),
        (((j + 1 : ℕ) : ℝ) * PowerSeries.coeff (j + 1) F * PowerSeries.coeff (n - 1 - j) M) := by
  intro F
  have hode := congrArg (PowerSeries.coeff (n - 1)) (deriv_subst_exp_smul_logOf M hM t)
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_derivative, map_smul, smul_eq_mul] at hode
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff (i + 1) F * ((i : ℝ) + 1) * PowerSeries.coeff j M),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i F * (PowerSeries.coeff (j + 1) M * ((j : ℝ) + 1)))] at hode
  have hns : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [Finset.sum_range_succ, Nat.succ_eq_add_one, hns] at hode
  have hM0 : PowerSeries.coeff 0 M = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hM
  simp only [Nat.sub_self, hM0, mul_one] at hode
  have hncast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast hns
  rw [hncast] at hode
  have hrhs : ∑ k ∈ Finset.range n,
      PowerSeries.coeff k F * (PowerSeries.coeff (n - 1 - k + 1) M * (((n - 1 - k : ℕ) : ℝ) + 1)) =
      ∑ k ∈ Finset.range n,
      PowerSeries.coeff k F * (((n - k : ℕ) : ℝ) * PowerSeries.coeff (n - k) M) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hsub : n - 1 - k + 1 = n - k := by omega
    have hcast : (((n - 1 - k : ℕ) : ℝ) + 1) = ((n - k : ℕ) : ℝ) := by exact_mod_cast hsub
    rw [hsub, hcast]; ring
  have hlhs : ∑ k ∈ Finset.range (n - 1),
      PowerSeries.coeff (k + 1) F * ((k : ℝ) + 1) * PowerSeries.coeff (n - 1 - k) M =
      ∑ k ∈ Finset.range (n - 1),
      (((k + 1 : ℕ) : ℝ) * PowerSeries.coeff (k + 1) F * PowerSeries.coeff (n - 1 - k) M) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [hrhs, hlhs] at hode
  linarith

private noncomputable def powCoeff (t : ℝ) (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m)))

private lemma powCoeff_zero (t : ℝ) (m : ℕ → ℝ) (hm0 : m 0 = 1) :
    powCoeff t m 0 = 1 := by
  unfold powCoeff
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  apply constantCoeff_subst_exp
  have hM : PowerSeries.constantCoeff (PowerSeries.mk m) = 1 := by
    rw [PowerSeries.constantCoeff_mk]; exact hm0
  simp [PowerSeries.constantCoeff_logOf hM]

private lemma powCoeff_congr (t : ℝ) (m₁ m₂ : ℕ → ℝ) (h0 : m₁ 0 = 1) (N : ℕ)
    (heq : ∀ k ≤ N, m₁ k = m₂ k) :
    ∀ n ≤ N, powCoeff t m₁ n = powCoeff t m₂ n := by
  have h0' : m₂ 0 = 1 := by rw [← heq 0 (Nat.zero_le N), h0]
  have hM₁ : PowerSeries.constantCoeff (PowerSeries.mk m₁) = 1 := by
    rw [PowerSeries.constantCoeff_mk]; exact h0
  have hM₂ : PowerSeries.constantCoeff (PowerSeries.mk m₂) = 1 := by
    rw [PowerSeries.constantCoeff_mk]; exact h0'
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnN
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [powCoeff_zero t m₁ h0, powCoeff_zero t m₂ h0']
    · have h1 := coeff_pow_recurrence (PowerSeries.mk m₁) hM₁ t n hn
      have h2 := coeff_pow_recurrence (PowerSeries.mk m₂) hM₂ t n hn
      dsimp only at h1 h2
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      apply mul_left_cancel₀ hne
      rw [powCoeff, powCoeff, h1, h2]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < n := Finset.mem_range.mp hj
        have hF : PowerSeries.coeff j ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m₁))) =
            PowerSeries.coeff j ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m₂))) :=
          ih j hj' (by omega)
        simp only [PowerSeries.coeff_mk]
        rw [hF, heq (n - j) (by omega)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < n - 1 := Finset.mem_range.mp hj
        have hF : PowerSeries.coeff (j + 1) ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m₁))) =
            PowerSeries.coeff (j + 1) ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m₂))) :=
          ih (j + 1) (by omega) (by omega)
        simp only [PowerSeries.coeff_mk]
        rw [hF, heq (n - 1 - j) (by omega)]

private lemma continuous_powCoeff (t : ℝ) (N : ℕ) :
    ∀ n ≤ N, Continuous (fun v : Fin N → ℝ =>
      powCoeff t (fun k => if h0 : k = 0 then 1 else if h : k ≤ N then v ⟨k - 1, by omega⟩ else 0) n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnN
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (fun v : Fin N → ℝ =>
        powCoeff t (fun k => if h0 : k = 0 then 1 else if h : k ≤ N then v ⟨k - 1, by omega⟩ else 0) 0) =
        fun _ => (1 : ℝ) := by
        ext v; exact powCoeff_zero t _ rfl
      rw [this]; exact continuous_const
    · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      have heq : (fun v : Fin N → ℝ =>
          powCoeff t (fun k => if h0 : k = 0 then 1 else if h : k ≤ N then v ⟨k - 1, by omega⟩ else 0) n) =
        fun v : Fin N → ℝ => (n : ℝ)⁻¹ * (
          t * (∑ j ∈ Finset.range n,
            powCoeff t (fun k => if h0 : k = 0 then 1 else if h : k ≤ N then v ⟨k - 1, by omega⟩ else 0) j *
            (((n - j : ℕ) : ℝ) * v ⟨n - j - 1, by omega⟩)) -
          ∑ j ∈ Finset.range (n - 1),
            (((j + 1 : ℕ) : ℝ) *
            powCoeff t (fun k => if h0 : k = 0 then 1 else if h : k ≤ N then v ⟨k - 1, by omega⟩ else 0) (j + 1) *
            v ⟨n - 1 - j - 1, by omega⟩)) := by
        ext v
        set m : ℕ → ℝ := fun k => if h0 : k = 0 then 1 else if h : k ≤ N then v ⟨k - 1, by omega⟩ else 0
        have hM : PowerSeries.constantCoeff (PowerSeries.mk m) = 1 := by
          rw [PowerSeries.constantCoeff_mk]; rfl
        have hrec := coeff_pow_recurrence (PowerSeries.mk m) hM t n hn
        dsimp only at hrec
        have hrec' : (n : ℝ) * powCoeff t m n = _ := hrec
        have hsum1 : ∑ j ∈ Finset.range n,
            PowerSeries.coeff j ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m))) *
            (((n - j : ℕ) : ℝ) * PowerSeries.coeff (n - j) (PowerSeries.mk m)) =
            ∑ j ∈ Finset.range n,
            powCoeff t m j * (((n - j : ℕ) : ℝ) * v ⟨n - j - 1, by omega⟩) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < n := Finset.mem_range.mp hj
          simp only [PowerSeries.coeff_mk, powCoeff]
          have h1 : n - j ≠ 0 := by omega
          have h2 : n - j ≤ N := by omega
          simp only [m, h1, ↓reduceDIte, h2]
        have hsum2 : ∑ j ∈ Finset.range (n - 1),
            (((j + 1 : ℕ) : ℝ) *
            PowerSeries.coeff (j + 1) ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m))) *
            PowerSeries.coeff (n - 1 - j) (PowerSeries.mk m)) =
            ∑ j ∈ Finset.range (n - 1),
            (((j + 1 : ℕ) : ℝ) * powCoeff t m (j + 1) * v ⟨n - 1 - j - 1, by omega⟩) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < n - 1 := Finset.mem_range.mp hj
          simp only [PowerSeries.coeff_mk, powCoeff]
          have h1 : n - 1 - j ≠ 0 := by omega
          have h2 : n - 1 - j ≤ N := by omega
          simp only [m, h1, ↓reduceDIte, h2]
        rw [hsum1, hsum2] at hrec'
        rw [← hrec', inv_mul_cancel_left₀ hne]
      rw [heq]
      refine continuous_const.mul (Continuous.sub (continuous_const.mul ?_) ?_)
      · refine continuous_finsetSum _ fun j hj => ?_
        have hj' : j < n := Finset.mem_range.mp hj
        exact (ih j hj' (by omega)).mul (continuous_const.mul (continuous_apply _))
      · refine continuous_finsetSum _ fun j hj => ?_
        have hj' : j < n - 1 := Finset.mem_range.mp hj
        exact (continuous_const.mul (ih (j + 1) (by omega) (by omega))).mul (continuous_apply _)

private lemma dotProduct_mulVec_left {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v w : n → ℝ) :
    dotProduct (M *ᵥ v) w = dotProduct v (Mᵀ *ᵥ w) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma hankel_posDef_quadrature (d : ℕ) (m : ℕ → ℝ) (hm0 : m 0 = 1)
    (hpos : ∀ v : Fin (d + 1) → ℝ, v ≠ 0 → 0 < ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * m ((i : ℕ) + (j : ℕ))) :
    ∃ (w x : Fin (d + 1) → ℝ),
      (∀ r, 0 ≤ w r) ∧
      (∑ r, w r = 1) ∧
      (∀ k ≤ 2 * d, ∑ r, w r * (x r) ^ k = m k) := by
  let G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j => m ((i : ℕ) + (j : ℕ))
  let H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j => m ((i : ℕ) + (j : ℕ) + 1)
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; change m ((j : ℕ) + (i : ℕ)) = m ((i : ℕ) + (j : ℕ)); rw [add_comm]
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; change m ((j : ℕ) + (i : ℕ) + 1) = m ((i : ℕ) + (j : ℕ) + 1); rw [add_comm (j : ℕ)]
  have hG_pos : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hG_herm, fun v hv => ?_⟩
    simp only [star_trivial, dotProduct, mulVec, G]
    have h := hpos v hv
    convert h using 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := hG_herm.eigenvectorUnitary
  let lam : Fin (d + 1) → ℝ := hG_herm.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := hG_pos.eigenvalues_pos
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hG_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_mul' : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hG_spec : G = U * diagonal lam * Uᵀ := by
    have h := hG_herm.spectral_theorem
    simpa [U, lam, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using h
  let S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U * diagonal (fun i => Real.sqrt (lam i)) * Uᵀ
  let Sinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := U * diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Uᵀ
  have hS_trans : Sᵀ = S := by
    simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSinv_trans : Sinvᵀ = Sinv := by
    simp [Sinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSS : S * S = G := by
    have hd : diagonal (fun i => Real.sqrt (lam i)) * diagonal (fun i => Real.sqrt (lam i)) = diagonal lam := by
      rw [diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (le_of_lt (hlam_pos i))
    calc S * S = U * (diagonal (fun i => Real.sqrt (lam i)) * (Uᵀ * U) * diagonal (fun i => Real.sqrt (lam i))) * Uᵀ := by
            simp [S, Matrix.mul_assoc]
      _ = U * diagonal lam * Uᵀ := by rw [hU_mul', Matrix.mul_one, hd]
      _ = G := hG_spec.symm
  have hSinvS : Sinv * S = 1 := by
    have hd : diagonal (fun i => (Real.sqrt (lam i))⁻¹) * diagonal (fun i => Real.sqrt (lam i)) = 1 := by
      rw [diagonal_mul_diagonal]
      rw [← diagonal_one]
      congr 1; ext i
      exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i)))
    calc Sinv * S = U * (diagonal (fun i => (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) * diagonal (fun i => Real.sqrt (lam i))) * Uᵀ := by
            simp [S, Sinv, Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by rw [hU_mul', Matrix.mul_one, hd]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Sinv * H * Sinv
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [A, Matrix.transpose_mul, hSinv_trans, Matrix.mul_assoc]
    have hHt : Hᵀ = H := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH_herm
    rw [hHt]
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := hA_herm.eigenvectorUnitary
  let x : Fin (d + 1) → ℝ := hA_herm.eigenvalues
  have hV_mul : V * Vᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose] using h
  have hV_mul' : Vᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose] using h
  have hA_spec : A = V * diagonal x * Vᵀ := by
    have h := hA_herm.spectral_theorem
    simpa [V, x, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using h
  have hA_pow : ∀ k : ℕ, A ^ k = V * diagonal (fun r => (x r) ^ k) * Vᵀ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, diagonal_one, Matrix.mul_one, hV_mul]
    | succ k ih =>
      rw [pow_succ, ih, hA_spec]
      calc (V * diagonal (fun r => x r ^ k) * Vᵀ) * (V * diagonal x * Vᵀ)
          = V * (diagonal (fun r => x r ^ k) * (Vᵀ * V) * diagonal x) * Vᵀ := by simp [Matrix.mul_assoc]
        _ = V * (diagonal (fun r => x r ^ k) * diagonal x) * Vᵀ := by rw [hV_mul', Matrix.mul_one]
        _ = V * diagonal (fun r => x r ^ (k + 1)) * Vᵀ := by
            rw [diagonal_mul_diagonal]
            simp only [← pow_succ]
  let e : Fin (d + 1) → (Fin (d + 1) → ℝ) := fun k i => if i = k then 1 else 0
  have hSe : ∀ k : Fin (d + 1), S *ᵥ e k = (A ^ (k : ℕ)) *ᵥ (S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < d + 1 := Nat.lt_of_succ_lt hk
      have hHe : H *ᵥ e ⟨k, hk'⟩ = G *ᵥ e ⟨k + 1, hk⟩ := by
        ext i
        simp only [mulVec, dotProduct, H, G, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        simp only [Nat.add_assoc]
      have hAstep : A *ᵥ (S *ᵥ e ⟨k, hk'⟩) = S *ᵥ e ⟨k + 1, hk⟩ := by
        calc A *ᵥ (S *ᵥ e ⟨k, hk'⟩)
            = (Sinv * H * (Sinv * S)) *ᵥ e ⟨k, hk'⟩ := by simp only [A, mulVec_mulVec, Matrix.mul_assoc]
          _ = Sinv *ᵥ (H *ᵥ e ⟨k, hk'⟩) := by rw [hSinvS, Matrix.mul_one, mulVec_mulVec]
          _ = Sinv *ᵥ (G *ᵥ e ⟨k + 1, hk⟩) := by rw [hHe]
          _ = ((Sinv * S) * S) *ᵥ e ⟨k + 1, hk⟩ := by
              rw [← hSS, mulVec_mulVec]
              exact congrArg (fun M => M *ᵥ e ⟨k + 1, hk⟩) (Matrix.mul_assoc Sinv S S).symm
          _ = S *ᵥ e ⟨k + 1, hk⟩ := by rw [hSinvS, Matrix.one_mul]
      rw [← hAstep, ih hk', pow_succ', mulVec_mulVec]
  let u0 : Fin (d + 1) → ℝ := Vᵀ *ᵥ (S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩)
  let w : Fin (d + 1) → ℝ := fun r => (u0 r) ^ 2
  refine ⟨w, x, fun r => sq_nonneg (u0 r), ?_, ?_⟩
  · have h0 : m 0 = dotProduct (e ⟨0, Nat.zero_lt_succ d⟩) (G *ᵥ e ⟨0, Nat.zero_lt_succ d⟩) := by
      simp [dotProduct, mulVec, G, e]
    rw [← hm0, h0, ← hSS, ← mulVec_mulVec, dotProduct_mulVec]
    have hS0 : e ⟨0, Nat.zero_lt_succ d⟩ ᵥ* S = S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩ := by
      conv_lhs => rw [← hS_trans]
      rw [vecMul_transpose]
    rw [hS0]
    have hV0 : dotProduct (S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩) (S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩) =
        dotProduct u0 u0 := by
      dsimp only [u0]
      rw [dotProduct_mulVec_left Vᵀ, Matrix.transpose_transpose, mulVec_mulVec, hV_mul, one_mulVec]
    rw [hV0]
    simp only [dotProduct, w, sq]
  · intro k hk
    have hij : ∃ (i j : Fin (d + 1)), (i : ℕ) + (j : ℕ) = k := by
      by_cases hkd : k ≤ d
      · exact ⟨⟨k, by omega⟩, ⟨0, by omega⟩, by simp⟩
      · exact ⟨⟨d, by omega⟩, ⟨k - d, by omega⟩, by dsimp; omega⟩
    rcases hij with ⟨i, j, hij⟩
    have hmij : m k = dotProduct (e i) (G *ᵥ e j) := by
      simp [dotProduct, mulVec, G, e, hij]
    rw [hmij, ← hSS, ← mulVec_mulVec, dotProduct_mulVec]
    have hSi : e i ᵥ* S = S *ᵥ e i := by
      conv_lhs => rw [← hS_trans]
      rw [vecMul_transpose]
    rw [hSi, hSe i, hSe j]
    have hAt : (A ^ (i : ℕ))ᵀ = A ^ (i : ℕ) := by
      rw [Matrix.transpose_pow]
      have : Aᵀ = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA_herm
      rw [this]
    have hAi : dotProduct (A ^ (i : ℕ) *ᵥ (S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩)) (A ^ (j : ℕ) *ᵥ (S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩)) =
        dotProduct (S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩) (A ^ k *ᵥ (S *ᵥ e ⟨0, Nat.zero_lt_succ d⟩)) := by
      rw [dotProduct_mulVec_left (A ^ (i : ℕ)), hAt, mulVec_mulVec, ← pow_add, hij]
    rw [hAi, hA_pow k]
    have hVdiag : ∀ v : Fin (d + 1) → ℝ,
        dotProduct v ((V * diagonal (fun r => x r ^ k) * Vᵀ) *ᵥ v) =
        dotProduct (Vᵀ *ᵥ v) (diagonal (fun r => x r ^ k) *ᵥ (Vᵀ *ᵥ v)) := by
      intro v
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec_left V, dotProduct_comm]
    rw [hVdiag]
    change ∑ r, w r * x r ^ k = dotProduct u0 (diagonal (fun r => x r ^ k) *ᵥ u0)
    simp only [dotProduct, mulVec_diagonal, w, sq]
    refine Finset.sum_congr rfl fun r _ => by ring

private noncomputable def discH {d : ℕ} (w x : Fin (d + 1) → ℝ) (z : ℂ) : ℂ :=
  ∑ r, (w r : ℂ) / (z - (x r : ℂ))

private noncomputable def discHt {d : ℕ} (w x : Fin (d + 1) → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((t - 1 : ℝ) : ℂ) * Complex.log z + (t : ℂ) * Complex.log (discH w x z))

private lemma discH_im_neg {d : ℕ} (w x : Fin (d + 1) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hwsum : ∑ r, w r = 1) {z : ℂ} (hz : 0 < z.im) :
    (discH w x z).im < 0 := by
  have him : (discH w x z).im = ∑ r, -(w r * z.im / Complex.normSq (z - (x r : ℂ))) := by
    simp only [discH, Complex.im_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.div_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, sub_zero]
    ring
  rw [him]
  have hpos_ex : ∃ r : Fin (d + 1), 0 < w r := by
    by_contra hall
    push Not at hall
    have h0 : ∑ r, w r ≤ 0 := Finset.sum_nonpos fun r _ => hall r
    linarith
  rcases hpos_ex with ⟨r₀, hr₀⟩
  have hsum_pos : 0 < ∑ r, w r * z.im / Complex.normSq (z - (x r : ℂ)) := by
    refine Finset.sum_pos' (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
    · exact div_nonneg (mul_nonneg (hw r) (le_of_lt hz)) (Complex.normSq_nonneg _)
    · have hne : z - (x r₀ : ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
        linarith
      exact div_pos (mul_pos hr₀ hz) (Complex.normSq_pos.mpr hne)
  rw [Finset.sum_neg_distrib]
  linarith

private lemma discHt_im_neg {d : ℕ} (w x : Fin (d + 1) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hwsum : ∑ r, w r = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {z : ℂ} (hz : 0 < z.im) :
    (discHt w x t z).im < 0 := by
  have hHneg : (discH w x z).im < 0 := discH_im_neg w x hw hwsum hz
  have hzarg0 : 0 < z.arg := by
    by_contra hle
    push Not at hle
    have hsin : Real.sin z.arg ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt (Complex.neg_pi_lt_arg z))
    have him : z.im = ‖z‖ * Real.sin z.arg := (Complex.sin_arg z).symm ▸ by
      have hne : ‖z‖ ≠ 0 := by
        intro h0
        have : z = 0 := norm_eq_zero.mp h0
        simp [this] at hz
      field_simp [hne]
    have : z.im ≤ 0 := him ▸ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hsin
    linarith
  have hzargpi : z.arg < Real.pi := by
    have hle := Complex.arg_le_pi z
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · have := Complex.arg_eq_pi_iff.mp h
      linarith [this.2]
  have hHarg0 : (discH w x z).arg < 0 := Complex.arg_neg_iff.mpr hHneg
  have hHargpi : -Real.pi < (discH w x z).arg := Complex.neg_pi_lt_arg _
  set ζ : ℂ := ((t - 1 : ℝ) : ℂ) * Complex.log z + (t : ℂ) * Complex.log (discH w x z)
  have hζim : ζ.im = (t - 1) * z.arg + t * (discH w x z).arg := by
    simp [ζ, Complex.log_im]
  have hneg : ζ.im < 0 := by
    rw [hζim]
    have h1 : (t - 1) * z.arg < 0 := mul_neg_of_neg_of_pos (by linarith) hzarg0
    have h2 : t * (discH w x z).arg < 0 := mul_neg_of_pos_of_neg ht0 hHarg0
    linarith
  have hgt : -Real.pi < ζ.im := by
    rw [hζim]
    have h1 : (t - 1) * Real.pi < (t - 1) * z.arg :=
      mul_lt_mul_of_neg_left hzargpi (by linarith)
    have h2 : t * (-Real.pi) < t * (discH w x z).arg :=
      mul_lt_mul_of_pos_left hHargpi ht0
    linarith
  change (Complex.exp ζ).im < 0
  rw [Complex.exp_im]
  have hsin : Real.sin ζ.im < 0 := by
    have : 0 < Real.sin (-ζ.im) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at this
    linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin

private lemma discHt_differentiableAt {d : ℕ} (w x : Fin (d + 1) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hwsum : ∑ r, w r = 1) (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (discHt w x t) z := by
  have hzslit : z ∈ Complex.slitPlane := Or.inr (ne_of_gt hz)
  have hHneg : (discH w x z).im < 0 := discH_im_neg w x hw hwsum hz
  have hHslit : discH w x z ∈ Complex.slitPlane := Or.inr (ne_of_lt hHneg)
  have hHdiff : DifferentiableAt ℂ (discH w x) z := by
    refine DifferentiableAt.fun_sum fun r _ => ?_
    refine DifferentiableAt.div (differentiableAt_const _)
      (differentiableAt_id.sub (differentiableAt_const _)) ?_
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  unfold discHt
  refine DifferentiableAt.cexp (DifferentiableAt.add ?_ ?_)
  · exact (differentiableAt_const _).mul (Complex.differentiableAt_log hzslit)
  · exact (differentiableAt_const _).mul ((Complex.differentiableAt_log hHslit).comp z hHdiff)

private noncomputable def discMc {d : ℕ} (w x : Fin (d + 1) → ℝ) (u : ℂ) : ℂ :=
  ∑ r, (w r : ℂ) / (1 - (x r : ℂ) * u)

private noncomputable def discG {d : ℕ} (w x : Fin (d + 1) → ℝ) (t : ℝ) (u : ℂ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.log (discMc w x u))

private lemma discMc_norm_sub_one_lt {d : ℕ} (w x : Fin (d + 1) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hwsum : ∑ r, w r = 1) {R : ℝ} (hR : ∀ r, |x r| < R) (hRpos : 0 < R)
    {u : ℂ} (hu : ‖u‖ < (3 * R)⁻¹) :
    ‖discMc w x u - 1‖ < 1 / 2 := by
  have h1 : discMc w x u - 1 = ∑ r, (w r : ℂ) * (((x r : ℂ) * u) / (1 - (x r : ℂ) * u)) := by
    have hsum1 : (1 : ℂ) = ∑ r, (w r : ℂ) := by
      exact_mod_cast hwsum.symm
    conv_lhs => rw [hsum1, discMc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne : (1 : ℂ) - (x r : ℂ) * u ≠ 0 := by
      intro h
      have hxu : ‖(x r : ℂ) * u‖ < 1 / 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |x r| * ‖u‖ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right (le_of_lt (hR r)) (norm_nonneg u)
          _ < R * (3 * R)⁻¹ := mul_lt_mul_of_pos_left hu hRpos
          _ = 1 / 3 := by field_simp
      have : (x r : ℂ) * u = 1 := by linear_combination -h
      rw [this, norm_one] at hxu
      norm_num at hxu
    field_simp [hne]
    ring
  rw [h1]
  calc ‖∑ r, (w r : ℂ) * (((x r : ℂ) * u) / (1 - (x r : ℂ) * u))‖
      ≤ ∑ r, ‖(w r : ℂ) * (((x r : ℂ) * u) / (1 - (x r : ℂ) * u))‖ := norm_sum_le _ _
    _ < ∑ r, w r * (1 / 2) := by
        have hpos_ex : ∃ r : Fin (d + 1), 0 < w r := by
          by_contra hall; push Not at hall
          have := Finset.sum_nonpos fun r (_ : r ∈ Finset.univ) => hall r
          linarith
        refine Finset.sum_lt_sum (fun r _ => ?_) ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw r), norm_div]
          have hxu : ‖(x r : ℂ) * u‖ < 1 / 3 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |x r| * ‖u‖ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right (le_of_lt (hR r)) (norm_nonneg u)
              _ < R * (3 * R)⁻¹ := mul_lt_mul_of_pos_left hu hRpos
              _ = 1 / 3 := by field_simp
          have hden : 2 / 3 < ‖(1 : ℂ) - (x r : ℂ) * u‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((x r : ℂ) * u)
            rw [norm_one] at this
            linarith
          have hdiv : ‖(x r : ℂ) * u‖ / ‖(1 : ℂ) - (x r : ℂ) * u‖ < 1 / 2 := by
            rw [div_lt_iff₀ (by linarith)]
            linarith
          exact mul_le_mul_of_nonneg_left (le_of_lt hdiv) (hw r)
        · rcases hpos_ex with ⟨r₀, hr₀⟩
          refine ⟨r₀, Finset.mem_univ _, ?_⟩
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw r₀), norm_div]
          have hxu : ‖(x r₀ : ℂ) * u‖ < 1 / 3 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |x r₀| * ‖u‖ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right (le_of_lt (hR r₀)) (norm_nonneg u)
              _ < R * (3 * R)⁻¹ := mul_lt_mul_of_pos_left hu hRpos
              _ = 1 / 3 := by field_simp
          have hden : 2 / 3 < ‖(1 : ℂ) - (x r₀ : ℂ) * u‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((x r₀ : ℂ) * u)
            rw [norm_one] at this
            linarith
          have hdiv : ‖(x r₀ : ℂ) * u‖ / ‖(1 : ℂ) - (x r₀ : ℂ) * u‖ < 1 / 2 := by
            rw [div_lt_iff₀ (by linarith)]
            linarith
          exact mul_lt_mul_of_pos_left hdiv hr₀
    _ = 1 / 2 := by rw [← Finset.sum_mul, hwsum, one_mul]

private lemma discMc_hasSum {d : ℕ} (w x : Fin (d + 1) → ℝ) {R : ℝ} (hR : ∀ r, |x r| < R)
    (hRpos : 0 < R) {u : ℂ} (hu : ‖u‖ < (3 * R)⁻¹) :
    HasSum (fun n : ℕ => ((∑ r, w r * (x r) ^ n : ℝ) : ℂ) * u ^ n) (discMc w x u) := by
  have hterm : ∀ r : Fin (d + 1),
      HasSum (fun n : ℕ => ((w r : ℂ) * ((x r : ℂ) * u) ^ n)) ((w r : ℂ) / (1 - (x r : ℂ) * u)) := by
    intro r
    have hxu : ‖(x r : ℂ) * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |x r| * ‖u‖ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right (le_of_lt (hR r)) (norm_nonneg u)
        _ < R * (3 * R)⁻¹ := mul_lt_mul_of_pos_left hu hRpos
        _ = 1 / 3 := by field_simp
        _ < 1 := by norm_num
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hxu).mul_left (w r : ℂ)
  have hsum := hasSum_sum fun r (_ : r ∈ Finset.univ) => hterm r
  unfold discMc
  refine hsum.congr_fun fun n => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => by rw [mul_pow]; ring

private lemma discMc_hasDerivAt {d : ℕ} (w x : Fin (d + 1) → ℝ) {R : ℝ} (hR : ∀ r, |x r| < R)
    (hRpos : 0 < R) {u : ℂ} (hu : ‖u‖ < (3 * R)⁻¹) :
    HasDerivAt (discMc w x) (∑ r, (w r : ℂ) * (x r : ℂ) / (1 - (x r : ℂ) * u) ^ 2) u := by
  have hterm : ∀ r : Fin (d + 1),
      HasDerivAt (fun v : ℂ => (w r : ℂ) / (1 - (x r : ℂ) * v))
        ((w r : ℂ) * (x r : ℂ) / (1 - (x r : ℂ) * u) ^ 2) u := by
    intro r
    have hne : (1 : ℂ) - (x r : ℂ) * u ≠ 0 := by
      intro h
      have hxu : ‖(x r : ℂ) * u‖ < 1 / 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |x r| * ‖u‖ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right (le_of_lt (hR r)) (norm_nonneg u)
          _ < R * (3 * R)⁻¹ := mul_lt_mul_of_pos_left hu hRpos
          _ = 1 / 3 := by field_simp
      have : (x r : ℂ) * u = 1 := by linear_combination -h
      rw [this, norm_one] at hxu; norm_num at hxu
    have hden : HasDerivAt (fun v : ℂ => 1 - (x r : ℂ) * v) (-(x r : ℂ)) u := by
      have h1 := (hasDerivAt_const u (1 : ℂ)).fun_sub ((hasDerivAt_id u).const_mul (x r : ℂ))
      simpa using h1
    have hdiv := (hasDerivAt_const u (w r : ℂ)).fun_div hden hne
    convert hdiv using 1
    ring
  unfold discMc
  exact HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => hterm r

private lemma discG_differentiableOn {d : ℕ} (w x : Fin (d + 1) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hwsum : ∑ r, w r = 1) (t : ℝ) {R : ℝ} (hR : ∀ r, |x r| < R) (hRpos : 0 < R) :
    DifferentiableOn ℂ (discG w x t) (Metric.ball 0 (3 * R)⁻¹) := by
  intro u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hlt := discMc_norm_sub_one_lt w x hw hwsum hR hRpos hu
  have hre : 0 < (discMc w x u).re := by
    have h1 : |(discMc w x u - 1).re| ≤ ‖discMc w x u - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_le.mp (le_trans h1 (le_of_lt hlt))).1]
  have hslit : discMc w x u ∈ Complex.slitPlane := Or.inl hre
  have hMdiff : DifferentiableAt ℂ (discMc w x) u := (discMc_hasDerivAt w x hR hRpos hu).differentiableAt
  exact (((Complex.differentiableAt_log hslit).comp u hMdiff).const_mul (t : ℂ)).cexp.differentiableWithinAt

private lemma discG_ode {d : ℕ} (w x : Fin (d + 1) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hwsum : ∑ r, w r = 1) (t : ℝ) {R : ℝ} (hR : ∀ r, |x r| < R) (hRpos : 0 < R)
    {u : ℂ} (hu : ‖u‖ < (3 * R)⁻¹) :
    deriv (discG w x t) u * discMc w x u = (t : ℂ) * discG w x t u * deriv (discMc w x) u := by
  have hlt := discMc_norm_sub_one_lt w x hw hwsum hR hRpos hu
  have hre : 0 < (discMc w x u).re := by
    have h1 : |(discMc w x u - 1).re| ≤ ‖discMc w x u - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_le.mp (le_trans h1 (le_of_lt hlt))).1]
  have hslit : discMc w x u ∈ Complex.slitPlane := Or.inl hre
  have hne : discMc w x u ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hMd : HasDerivAt (discMc w x) (deriv (discMc w x) u) u :=
    (discMc_hasDerivAt w x hR hRpos hu).differentiableAt.hasDerivAt
  have hlog : HasDerivAt (fun v => Complex.log (discMc w x v)) ((discMc w x u)⁻¹ * deriv (discMc w x) u) u :=
    (Complex.hasDerivAt_log hslit).comp u hMd
  have hGd : HasDerivAt (discG w x t) (discG w x t u * ((t : ℂ) * ((discMc w x u)⁻¹ * deriv (discMc w x) u))) u := by
    unfold discG
    exact (hlog.const_mul (t : ℂ)).cexp
  rw [hGd.deriv]
  field_simp [hne]

private lemma powerSeries_eq_zero_of_sum_zero {d : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hsumm : Summable (fun n => ‖d n‖ * s ^ n))
    (hzero : ∀ u : ℂ, ‖u‖ < s → (∑' n, d n * u ^ n) = 0) :
    ∀ n, d n = 0 := by
  intro n
  induction n generalizing d with
  | zero =>
    have h0 := hzero 0 (by simpa using hs)
    have hts : (∑' k, d k * (0 : ℂ) ^ k) = d 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [zero_pow hk]
    rw [hts] at h0; exact h0
  | succ n ih =>
    have hd0 : d 0 = 0 := by
      have h0 := hzero 0 (by simpa using hs)
      have hts : (∑' k, d k * (0 : ℂ) ^ k) = d 0 := by
        rw [tsum_eq_single 0]
        · simp
        · intro k hk; simp [zero_pow hk]
      rw [hts] at h0; exact h0
    have hsumm' : Summable (fun k => ‖d (k + 1)‖ * s ^ k) := by
      have h1 : Summable (fun k => ‖d (k + 1)‖ * s ^ (k + 1)) :=
        (summable_nat_add_iff 1).mpr hsumm
      refine (h1.mul_right s⁻¹).congr fun k => ?_
      rw [pow_succ]; field_simp [ne_of_gt hs]
    apply ih hsumm'
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      have hcont : ContinuousOn (fun v : ℂ => ∑' k, d (k + 1) * v ^ k) (Metric.ball 0 s) := by
        refine continuousOn_tsum (u := fun k => ‖d (k + 1)‖ * s ^ k)
          (fun k => (continuous_const.mul (continuous_pow k)).continuousOn) hsumm' fun k v hv => ?_
        rw [Metric.mem_ball, dist_zero_right] at hv
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) (le_of_lt hv) k) (norm_nonneg _)
      have hzero_ne : ∀ v : ℂ, ‖v‖ < s → v ≠ 0 → (∑' k, d (k + 1) * v ^ k) = 0 := by
        intro v hv hv0
        have hsum_v : Summable (fun k => d k * v ^ k) := by
          refine Summable.of_norm (hsumm.of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_)
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) (le_of_lt hv) k) (norm_nonneg _)
        have h1 := hzero v hv
        rw [hsum_v.tsum_eq_zero_add, hd0, pow_zero, mul_one, zero_add] at h1
        have h2 : (∑' k, d (k + 1) * v ^ (k + 1)) = v * ∑' k, d (k + 1) * v ^ k := by
          rw [← tsum_mul_left]
          congr 1; ext k; rw [pow_succ]; ring
        rw [h2] at h1
        exact (mul_eq_zero.mp h1).resolve_left hv0
      have htend : Filter.Tendsto (fun m : ℕ => ((s / (m + 2 : ℕ) : ℝ) : ℂ)) Filter.atTop (nhds (0 : ℂ)) := by
        have hreal : Filter.Tendsto (fun m : ℕ => s / (m + 2 : ℕ)) Filter.atTop (nhds (0 : ℝ)) := by
          simpa using tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
        have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa [Function.comp_def] using hc
      have htend_val : Filter.Tendsto (fun m : ℕ => ∑' k, d (k + 1) * (((s / (m + 2 : ℕ) : ℝ) : ℂ)) ^ k)
          Filter.atTop (nhds (∑' k, d (k + 1) * (0 : ℂ) ^ k)) := by
        have hca : ContinuousAt (fun v : ℂ => ∑' k, d (k + 1) * v ^ k) 0 :=
          hcont.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa using hs))
        exact hca.tendsto.comp htend
      have hev : ∀ m : ℕ, (∑' k, d (k + 1) * (((s / (m + 2 : ℕ) : ℝ) : ℂ)) ^ k) = 0 := by
        intro m
        have hmpos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        have hnorm : ‖((s / (m + 2 : ℕ) : ℝ) : ℂ)‖ < s := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hs hmpos)]
          rw [div_lt_iff₀ hmpos]
          have : (1 : ℝ) < (m + 2 : ℕ) := by exact_mod_cast (by omega : 1 < m + 2)
          nlinarith
        have hne : ((s / (m + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (div_pos hs hmpos)
        exact hzero_ne _ hnorm hne
      simp only [hev] at htend_val
      exact tendsto_nhds_unique htend_val tendsto_const_nhds
    · have hsum_u : Summable (fun k => d k * u ^ k) := by
        refine Summable.of_norm (hsumm.of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) k) (norm_nonneg _)
      have h1 := hzero u hu
      rw [hsum_u.tsum_eq_zero_add, hd0, pow_zero, mul_one, zero_add] at h1
      have h2 : (∑' k, d (k + 1) * u ^ (k + 1)) = u * ∑' k, d (k + 1) * u ^ k := by
        rw [← tsum_mul_left]
        congr 1; ext k; rw [pow_succ]; ring
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hu0

private lemma powerSeries_hasDerivAt {c : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hsumm : Summable (fun n => ‖c n‖ * s ^ n)) {u : ℂ} (hu : ‖u‖ < s) :
    HasDerivAt (fun v => ∑' n, c n * v ^ n) (∑' n, ((n + 1 : ℕ) : ℂ) * c (n + 1) * u ^ n) u := by
  let r : ℝ := (‖u‖ + s) / 2
  have hur : ‖u‖ < r := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [r]; linarith
  have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg u) hur
  have hbound : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * r ^ n) := by
    have hq : r / s < 1 := (div_lt_one hs).mpr hrs
    have hq0 : 0 ≤ r / s := div_nonneg (le_of_lt hrpos) (le_of_lt hs)
    have hnat : ∃ C : ℝ, ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (r / s) ^ n ≤ C := by
      have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (r / s) ^ n) Filter.atTop (nhds 0) := by
        have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
        simpa [add_mul] using h1.add h2
      rcases htend.bddAbove_range with ⟨C, hC⟩
      exact ⟨C, fun n => by simpa [Nat.cast_add, Nat.cast_one] using hC (Set.mem_range_self n)⟩
    rcases hnat with ⟨C, hC⟩
    have hcs : Summable (fun n : ℕ => (C / s) * (‖c (n + 1)‖ * s ^ (n + 1))) :=
      ((summable_nat_add_iff 1).mpr hsumm).mul_left (C / s)
    refine hcs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hrpow : ∀ y : ℝ, y ^ n = (y / s) ^ n * (s⁻¹ * s ^ (n + 1)) := fun y => by
      rw [div_pow, pow_succ]
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp [hs0]
    have heq : ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * r ^ n =
        (((n + 1 : ℕ) : ℝ) * (r / s) ^ n) * (s⁻¹ * (‖c (n + 1)‖ * s ^ (n + 1))) := by
      rw [hrpow r]; ring
    rw [heq]
    calc (((n + 1 : ℕ) : ℝ) * (r / s) ^ n) * (s⁻¹ * (‖c (n + 1)‖ * s ^ (n + 1)))
        ≤ C * (s⁻¹ * (‖c (n + 1)‖ * s ^ (n + 1))) :=
          mul_le_mul_of_nonneg_right (hC n) (by positivity)
      _ = C / s * (‖c (n + 1)‖ * s ^ (n + 1)) := by ring
  have hderiv := hasDerivAt_tsum_of_isPreconnected (α := ℕ) (𝕜 := ℂ) (F := ℂ)
    (g := fun n (v : ℂ) => c n * v ^ n)
    (g' := fun n (v : ℂ) => if n = 0 then 0 else (n : ℂ) * c n * v ^ (n - 1))
    (u := fun n => if n = 0 then 0 else (n : ℝ) * ‖c n‖ * r ^ (n - 1))
    (t := Metric.ball 0 r) (y₀ := (0 : ℂ))
    (by
      rw [← summable_nat_add_iff 1]
      simpa using hbound)
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n v _ => by
      cases n with
      | zero => simpa using hasDerivAt_const v (c 0)
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        convert ((hasDerivAt_pow (n + 1) v).const_mul (c (n + 1))) using 1
        simp; ring)
    (fun n v hv => by
      rw [Metric.mem_ball, dist_zero_right] at hv
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) (le_of_lt hv) n) (by positivity))
    (by simpa [Metric.mem_ball, dist_zero_right] using hrpos)
    (by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0])
    (by simpa [Metric.mem_ball, dist_zero_right] using hur)
  have hsum_d : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else (n : ℂ) * c n * u ^ (n - 1)) := by
    refine Summable.of_norm ?_
    rw [← summable_nat_add_iff 1]
    refine hbound.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hur) n) (by positivity)
  convert hderiv using 1
  rw [hsum_d.tsum_eq_zero_add]
  simp

private lemma discG_hasSum {d : ℕ} (w x : Fin (d + 1) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hwsum : ∑ r, w r = 1) (t : ℝ) {R : ℝ} (hR : ∀ r, |x r| < R) (hRpos : 0 < R)
    {r₀ : ℝ} (hr₀pos : 0 < r₀) (hr₀lt : r₀ < (3 * R)⁻¹) :
    let m : ℕ → ℝ := fun n => ∑ r, w r * (x r) ^ n
    Summable (fun n => ‖(powCoeff t m n : ℂ)‖ * r₀ ^ n) ∧
    ∀ u : ℂ, ‖u‖ < r₀ → HasSum (fun n => (powCoeff t m n : ℂ) * u ^ n) (discG w x t u) := by
  intro m
  let r₁ : ℝ := (r₀ + (3 * R)⁻¹) / 2
  have hr₀₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁lt : r₁ < (3 * R)⁻¹ := by dsimp [r₁]; linarith
  have hr₁pos : 0 < r₁ := lt_trans hr₀pos hr₀₁
  let r₀nn : NNReal := ⟨r₀, le_of_lt hr₀pos⟩
  let r₁nn : NNReal := ⟨r₁, le_of_lt hr₁pos⟩
  have hdiff_cl : DifferentiableOn ℂ (discG w x t) (Metric.closedBall 0 r₁nn) := by
    refine (discG_differentiableOn w x hw hwsum t hR hRpos).mono fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hu hr₁lt
  have hfps := hdiff_cl.hasFPowerSeriesOnBall (show (0 : NNReal) < r₁nn from hr₁pos)
  let g : ℕ → ℂ := fun n => cauchyPowerSeries (discG w x t) 0 r₁nn n (fun _ => 1)
  have hg_sum : ∀ u : ℂ, ‖u‖ < r₁ → HasSum (fun n => g n * u ^ n) (discG w x t u) := by
    intro u hu
    have hmem : u ∈ Metric.eball (0 : ℂ) r₁nn := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact_mod_cast hu
    have hs := hfps.hasSum hmem
    simp only [zero_add] at hs
    refine hs.congr_fun fun n => ?_
    have := (cauchyPowerSeries (discG w x t) 0 r₁nn n).map_smul_univ (fun _ : Fin n => u) (fun _ => (1 : ℂ))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    rw [this]; ring
  have hg_summ : Summable (fun n => ‖g n‖ * r₀ ^ n) := by
    have hrad : (r₀nn : ENNReal) < (cauchyPowerSeries (discG w x t) 0 r₁nn).radius := by
      calc (r₀nn : ENNReal) < (r₁nn : ENNReal) := by exact_mod_cast hr₀₁
        _ ≤ _ := hfps.r_le
    have hs := (cauchyPowerSeries (discG w x t) 0 r₁nn).summable_norm_mul_pow hrad
    refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hr₀pos) n)
    have := (cauchyPowerSeries (discG w x t) 0 r₁nn n).le_opNorm (fun _ : Fin n => (1 : ℂ))
    simp [g]
  have hm_summ : Summable (fun n => ‖(m n : ℂ)‖ * r₀ ^ n) := by
    have hgeom : Summable (fun n : ℕ => (R * r₀) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by
        calc R * r₀ < R * (3 * R)⁻¹ := mul_lt_mul_of_pos_left hr₀lt hRpos
          _ = 1 / 3 := by field_simp
          _ < 1 := by norm_num)
    refine hgeom.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hm_le : |m n| ≤ R ^ n := by
      calc |∑ r, w r * x r ^ n| ≤ ∑ r, |w r * x r ^ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r, w r * R ^ n := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul, abs_of_nonneg (hw r), abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_of_lt (hR r)) n) (hw r)
        _ = R ^ n := by rw [← Finset.sum_mul, hwsum, one_mul]
    exact mul_le_mul_of_nonneg_right hm_le (pow_nonneg (le_of_lt hr₀pos) n)
  have hg_eq : ∀ n, g n = (powCoeff t m n : ℂ) := by
    let s : ℝ := r₀ / 2
    have hspos : 0 < s := by dsimp [s]; linarith
    have hsr₀ : s < r₀ := by dsimp [s]; linarith
    have hsr₁ : s < r₁ := lt_trans hsr₀ hr₀₁
    have hslt : s < (3 * R)⁻¹ := lt_trans hsr₀ hr₀lt
    have hg_deriv : ∀ u : ℂ, ‖u‖ < s →
        deriv (discG w x t) u = ∑' n, ((n + 1 : ℕ) : ℂ) * g (n + 1) * u ^ n := by
      intro u hu
      have hd := powerSeries_hasDerivAt hr₀pos hg_summ (lt_trans hu hsr₀)
      have heq_fn : (fun v => ∑' n, g n * v ^ n) =ᶠ[nhds u] discG w x t := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball 0 r₁ by
          rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hu hsr₁)] with v hv
        rw [Metric.mem_ball, dist_zero_right] at hv
        exact (hg_sum v hv).tsum_eq
      exact (hd.congr_of_eventuallyEq heq_fn.symm).deriv
    have hm_deriv : ∀ u : ℂ, ‖u‖ < s →
        deriv (discMc w x) u = ∑' n, ((n + 1 : ℕ) : ℂ) * (m (n + 1) : ℂ) * u ^ n := by
      intro u hu
      have hd := powerSeries_hasDerivAt hr₀pos hm_summ (lt_trans hu hsr₀)
      have heq_fn : (fun v => ∑' n, (m n : ℂ) * v ^ n) =ᶠ[nhds u] discMc w x := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball 0 (3 * R)⁻¹ by
          rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hu hslt)] with v hv
        rw [Metric.mem_ball, dist_zero_right] at hv
        exact (discMc_hasSum w x hR hRpos hv).tsum_eq
      exact (hd.congr_of_eventuallyEq heq_fn.symm).deriv
    have hnat_half : ∃ C : ℝ, ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n ≤ C := by
      have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
        have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        simpa [add_mul] using h1.add h2
      rcases htend.bddAbove_range with ⟨C, hC⟩
      exact ⟨C, fun n => by simpa [Nat.cast_add, Nat.cast_one] using hC (Set.mem_range_self n)⟩
    have hgd_summ : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * g (n + 1)‖ * s ^ n) := by
      rcases hnat_half with ⟨C, hC⟩
      have hcs : Summable (fun n : ℕ => (C / r₀) * (‖g (n + 1)‖ * r₀ ^ (n + 1))) :=
        ((summable_nat_add_iff 1).mpr hg_summ).mul_left (C / r₀)
      refine hcs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
      rw [norm_mul, Complex.norm_natCast]
      have hr₀0 : r₀ ≠ 0 := ne_of_gt hr₀pos
      have hspow : s ^ n = (1 / 2 : ℝ) ^ n * (r₀⁻¹ * r₀ ^ (n + 1)) := by
        simp only [s, div_pow, one_pow, pow_succ]; field_simp [hr₀0]
      have heq : ((n + 1 : ℕ) : ℝ) * ‖g (n + 1)‖ * s ^ n =
          (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) * (r₀⁻¹ * (‖g (n + 1)‖ * r₀ ^ (n + 1))) := by
        rw [hspow]; ring
      rw [heq]
      calc (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) * (r₀⁻¹ * (‖g (n + 1)‖ * r₀ ^ (n + 1)))
          ≤ C * (r₀⁻¹ * (‖g (n + 1)‖ * r₀ ^ (n + 1))) :=
            mul_le_mul_of_nonneg_right (hC n) (by positivity)
        _ = C / r₀ * (‖g (n + 1)‖ * r₀ ^ (n + 1)) := by ring
    have hmd_summ : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * (m (n + 1) : ℂ)‖ * s ^ n) := by
      rcases hnat_half with ⟨C, hC⟩
      have hcs : Summable (fun n : ℕ => (C / r₀) * (‖(m (n + 1) : ℂ)‖ * r₀ ^ (n + 1))) :=
        ((summable_nat_add_iff 1).mpr hm_summ).mul_left (C / r₀)
      refine hcs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
      rw [norm_mul, Complex.norm_natCast]
      have hr₀0 : r₀ ≠ 0 := ne_of_gt hr₀pos
      have hspow : s ^ n = (1 / 2 : ℝ) ^ n * (r₀⁻¹ * r₀ ^ (n + 1)) := by
        simp only [s, div_pow, one_pow, pow_succ]; field_simp [hr₀0]
      have heq : ((n + 1 : ℕ) : ℝ) * ‖(m (n + 1) : ℂ)‖ * s ^ n =
          (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) * (r₀⁻¹ * (‖(m (n + 1) : ℂ)‖ * r₀ ^ (n + 1))) := by
        rw [hspow]; ring
      rw [heq]
      calc (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) * (r₀⁻¹ * (‖(m (n + 1) : ℂ)‖ * r₀ ^ (n + 1)))
          ≤ C * (r₀⁻¹ * (‖(m (n + 1) : ℂ)‖ * r₀ ^ (n + 1))) :=
            mul_le_mul_of_nonneg_right (hC n) (by positivity)
        _ = C / r₀ * (‖(m (n + 1) : ℂ)‖ * r₀ ^ (n + 1)) := by ring
    let lhs_c : ℕ → ℂ := fun k =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (((p.1 + 1 : ℕ) : ℂ) * g (p.1 + 1)) * (m p.2 : ℂ)
    let rhs_c : ℕ → ℂ := fun k =>
      (t : ℂ) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, g p.1 * (((p.2 + 1 : ℕ) : ℂ) * (m (p.2 + 1) : ℂ))
    have hcoeff_eq : ∀ k, lhs_c k = rhs_c k := by
      have hg_s : Summable (fun n => ‖g n‖ * s ^ n) :=
        hg_summ.of_nonneg_of_le (fun n => by positivity) fun n =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hspos) (le_of_lt hsr₀) n) (norm_nonneg _)
      have hm_s : Summable (fun n => ‖(m n : ℂ)‖ * s ^ n) :=
        hm_summ.of_nonneg_of_le (fun n => by positivity) fun n =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hspos) (le_of_lt hsr₀) n) (norm_nonneg _)
      have hlhs_summ : Summable (fun k => ‖lhs_c k‖ * s ^ k) := by
        have hA : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * g (n + 1) * (s : ℂ) ^ n‖) := by
          refine hgd_summ.congr fun n => ?_
          simp [abs_of_pos hspos]
        have hB : Summable (fun n => ‖(m n : ℂ) * (s : ℂ) ^ n‖) := by
          refine hm_s.congr fun n => ?_
          simp [abs_of_pos hspos]
        have hdiag := summable_norm_sum_mul_antidiagonal_of_summable_norm hA hB
        refine hdiag.congr fun k => ?_
        have hpow : ‖lhs_c k * (s : ℂ) ^ k‖ = ‖lhs_c k‖ * s ^ k := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
        rw [← hpow]
        congr 1
        simp only [lhs_c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hp', pow_add]; ring
      have hrhs_summ : Summable (fun k => ‖rhs_c k‖ * s ^ k) := by
        have hA : Summable (fun n => ‖g n * (s : ℂ) ^ n‖) := by
          refine hg_s.congr fun n => ?_
          simp [abs_of_pos hspos]
        have hB : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * (m (n + 1) : ℂ) * (s : ℂ) ^ n‖) := by
          refine hmd_summ.congr fun n => ?_
          simp [abs_of_pos hspos]
        have hdiag := (summable_norm_sum_mul_antidiagonal_of_summable_norm hA hB).mul_left |t|
        refine hdiag.congr fun k => ?_
        have hpow : ‖rhs_c k * (s : ℂ) ^ k‖ = ‖rhs_c k‖ * s ^ k := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
        rw [← hpow]
        simp only [rhs_c, mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        congr 1
        rw [← norm_mul]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hp', pow_add]; ring
      have hdiff_summ : Summable (fun k => ‖lhs_c k - rhs_c k‖ * s ^ k) := by
        refine (hlhs_summ.add hrhs_summ).of_nonneg_of_le (fun k => by positivity) fun k => ?_
        calc ‖lhs_c k - rhs_c k‖ * s ^ k ≤ (‖lhs_c k‖ + ‖rhs_c k‖) * s ^ k :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg (le_of_lt hspos) k)
          _ = ‖lhs_c k‖ * s ^ k + ‖rhs_c k‖ * s ^ k := add_mul _ _ _
      intro k
      apply sub_eq_zero.mp
      refine powerSeries_eq_zero_of_sum_zero hspos hdiff_summ (fun u hu => ?_) k
      have h1 : (∑' n, ((n + 1 : ℕ) : ℂ) * g (n + 1) * u ^ n) * (∑' n, (m n : ℂ) * u ^ n) =
          ∑' n, lhs_c n * u ^ n := by
        have hA : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * g (n + 1) * u ^ n‖) :=
          hgd_summ.of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
            rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) n) (norm_nonneg _)
        have hB : Summable (fun n => ‖(m n : ℂ) * u ^ n‖) :=
          hm_s.of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
            rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) n) (norm_nonneg _)
        rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA hB]
        congr 1; ext n; simp only [lhs_c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hp', pow_add]; ring
      have h2 : (t : ℂ) * ((∑' n, g n * u ^ n) * (∑' n, ((n + 1 : ℕ) : ℂ) * (m (n + 1) : ℂ) * u ^ n)) =
          ∑' n, rhs_c n * u ^ n := by
        have hA : Summable (fun n => ‖g n * u ^ n‖) :=
          hg_s.of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
            rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) n) (norm_nonneg _)
        have hB : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * (m (n + 1) : ℂ) * u ^ n‖) :=
          hmd_summ.of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
            rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) n) (norm_nonneg _)
        rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA hB, ← tsum_mul_left]
        congr 1; ext n; simp only [rhs_c, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hp', pow_add]; ring
      have hode := discG_ode w x hw hwsum t hR hRpos (lt_trans hu hslt)
      rw [hg_deriv u hu, hm_deriv u hu, ← (hg_sum u (lt_trans hu hsr₁)).tsum_eq,
        ← (discMc_hasSum w x hR hRpos (lt_trans hu hslt)).tsum_eq] at hode
      have hode' : (∑' n, lhs_c n * u ^ n) = (∑' n, rhs_c n * u ^ n) := by
        rw [← h1, ← h2, ← mul_assoc]; exact hode
      have hS1 : Summable (fun n => lhs_c n * u ^ n) :=
        Summable.of_norm (hlhs_summ.of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
          rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) n) (norm_nonneg _))
      have hS2 : Summable (fun n => rhs_c n * u ^ n) :=
        Summable.of_norm (hrhs_summ.of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
          rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) n) (norm_nonneg _))
      calc (∑' n, (lhs_c n - rhs_c n) * u ^ n)
          = ∑' n, (lhs_c n * u ^ n - rhs_c n * u ^ n) := by congr 1; ext n; ring
        _ = (∑' n, lhs_c n * u ^ n) - (∑' n, rhs_c n * u ^ n) := hS1.tsum_sub hS2
        _ = 0 := sub_eq_zero.mpr hode'
    have hm0 : m 0 = 1 := by simp [m, hwsum]
    have hM0 : PowerSeries.constantCoeff (PowerSeries.mk m) = 1 := by
      rw [PowerSeries.constantCoeff_mk]; exact hm0
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [powCoeff_zero t m hm0]
        have h0 := (hg_sum 0 (by simpa using hr₁pos)).tsum_eq
        have hts : (∑' k, g k * (0 : ℂ) ^ k) = g 0 := by
          rw [tsum_eq_single 0]
          · simp
          · intro k hk; simp [zero_pow hk]
        rw [hts] at h0
        have hG0 : discG w x t 0 = 1 := by
          have hMc0 : discMc w x 0 = 1 := by
            simp only [discMc, mul_zero, sub_zero, div_one]; exact_mod_cast hwsum
          simp [discG, hMc0]
        rw [h0, hG0]; simp
      · have hce := hcoeff_eq (n - 1)
        simp only [lhs_c, rhs_c] at hce
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (((i + 1 : ℕ) : ℂ) * g (i + 1)) * (m j : ℂ)),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g i * (((j + 1 : ℕ) : ℂ) * (m (j + 1) : ℂ)))] at hce
        have hns : n - 1 + 1 = n := Nat.sub_add_cancel hn
        rw [Finset.sum_range_succ, Nat.succ_eq_add_one, hns] at hce
        simp only [Nat.sub_self, hm0, Complex.ofReal_one, mul_one] at hce
        have hrec := congrArg (fun r : ℝ => (r : ℂ)) (coeff_pow_recurrence (PowerSeries.mk m) hM0 t n hn)
        push_cast at hrec
        have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
        apply mul_left_cancel₀ hne
        rw [powCoeff, hrec]
        have hsum1 : ∑ j ∈ Finset.range n, g j * (((n - 1 - j + 1 : ℕ) : ℂ) * (m (n - 1 - j + 1) : ℂ)) =
            ∑ j ∈ Finset.range n, ((PowerSeries.coeff (R := ℝ) j ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m))) : ℝ) : ℂ) *
              (((n - j : ℕ) : ℂ) * ((PowerSeries.coeff (R := ℝ) (n - j) (PowerSeries.mk m) : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < n := Finset.mem_range.mp hj
          have hsub : n - 1 - j + 1 = n - j := by omega
          rw [ih j hj', powCoeff, hsub, PowerSeries.coeff_mk]
        have hsum2 : ∑ j ∈ Finset.range (n - 1), (((j + 1 : ℕ) : ℂ) * g (j + 1)) * (m (n - 1 - j) : ℂ) =
            ∑ j ∈ Finset.range (n - 1), ((((j : ℂ) + 1) *
              ((PowerSeries.coeff (R := ℝ) (j + 1) ((PowerSeries.exp ℝ).subst (t • PowerSeries.logOf (PowerSeries.mk m))) : ℝ) : ℂ)) *
              ((PowerSeries.coeff (R := ℝ) (n - 1 - j) (PowerSeries.mk m) : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < n - 1 := Finset.mem_range.mp hj
          rw [ih (j + 1) (by omega), powCoeff, PowerSeries.coeff_mk]
          push_cast; rfl
        rw [hsum1, hsum2] at hce
        linear_combination hce
  refine ⟨?_, ?_⟩
  · exact hg_summ.congr fun n => by rw [hg_eq n]
  · intro u hu
    exact (hg_sum u (lt_trans hu hr₀₁)).congr_fun fun n => by rw [hg_eq n]

private lemma discHt_eq_inv_mul_G {d : ℕ} (w x : Fin (d + 1) → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hwsum : ∑ r, w r = 1) (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    discHt w x t z = z⁻¹ * discG w x t z⁻¹ := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hHneg : (discH w x z).im < 0 := discH_im_neg w x hw hwsum hz
  have hH0 : discH w x z ≠ 0 := by intro h; rw [h] at hHneg; simp at hHneg
  have hzH : z * discH w x z = discMc w x z⁻¹ := by
    simp only [discH, discMc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne : z - (x r : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hne' : (1 : ℂ) - (x r : ℂ) * z⁻¹ ≠ 0 := by
      intro h
      apply hne
      have := congrArg (· * z) h
      simp [sub_mul, mul_assoc, inv_mul_cancel₀ hz0] at this
      linear_combination this
    field_simp [hz0, hne, hne']
  have hzarg0 : 0 < z.arg := by
    by_contra hle; push Not at hle
    have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt (Complex.neg_pi_lt_arg z))
    have him : z.im = ‖z‖ * Real.sin z.arg := (Complex.sin_arg z).symm ▸ by
      have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      field_simp [this]
    have : z.im ≤ 0 := him ▸ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hsin
    linarith
  have hzargpi : z.arg < Real.pi := by
    rcases lt_or_eq_of_le (Complex.arg_le_pi z) with h | h
    · exact h
    · linarith [(Complex.arg_eq_pi_iff.mp h).2]
  have hHarg0 : (discH w x z).arg < 0 := Complex.arg_neg_iff.mpr hHneg
  have hHargpi : -Real.pi < (discH w x z).arg := Complex.neg_pi_lt_arg _
  have hlog_mul : Complex.log (z * discH w x z) = Complex.log z + Complex.log (discH w x z) :=
    (Complex.log_mul_eq_add_log_iff hz0 hH0).mpr ⟨by linarith, by linarith⟩
  unfold discHt discG
  rw [← hzH, hlog_mul]
  have hexp_log : Complex.exp (-(Complex.log z)) = z⁻¹ := by
    rw [Complex.exp_neg, Complex.exp_log hz0]
  rw [← hexp_log, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∑ i ∈ s, f i) ^ t ≤ ∑ i ∈ s, (f i) ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (ne_of_gt ht0)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 : (f a + ∑ i ∈ s, f i) ^ t ≤ (f a) ^ t + (∑ i ∈ s, f i) ^ t := by
      rcases eq_or_lt_of_le ha0 with hfa | hfa
      · rw [← hfa, zero_add, Real.zero_rpow (ne_of_gt ht0), zero_add]
      · rcases eq_or_lt_of_le hs0 with hfs | hfs
        · rw [← hfs, add_zero, Real.zero_rpow (ne_of_gt ht0), add_zero]
        · have htot : 0 < f a + ∑ i ∈ s, f i := add_pos hfa hfs
          have h1 : f a / (f a + ∑ i ∈ s, f i) ≤ (f a / (f a + ∑ i ∈ s, f i)) ^ t := by
            have hle1 : f a / (f a + ∑ i ∈ s, f i) ≤ 1 := (div_le_one htot).mpr (by linarith)
            have hge0 : 0 ≤ f a / (f a + ∑ i ∈ s, f i) := div_nonneg ha0 (le_of_lt htot)
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hge0 hle1 (le_of_lt ht0) (le_of_lt ht1)
          have h2' : (∑ i ∈ s, f i) / (f a + ∑ i ∈ s, f i) ≤ ((∑ i ∈ s, f i) / (f a + ∑ i ∈ s, f i)) ^ t := by
            have hle1 : (∑ i ∈ s, f i) / (f a + ∑ i ∈ s, f i) ≤ 1 := (div_le_one htot).mpr (by linarith)
            have hge0 : 0 ≤ (∑ i ∈ s, f i) / (f a + ∑ i ∈ s, f i) := div_nonneg hs0 (le_of_lt htot)
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hge0 hle1 (le_of_lt ht0) (le_of_lt ht1)
          have hsum : (1 : ℝ) ≤ (f a / (f a + ∑ i ∈ s, f i)) ^ t + ((∑ i ∈ s, f i) / (f a + ∑ i ∈ s, f i)) ^ t := by
            have hadd : f a / (f a + ∑ i ∈ s, f i) + (∑ i ∈ s, f i) / (f a + ∑ i ∈ s, f i) = 1 := by
              rw [← add_div, div_self (ne_of_gt htot)]
            linarith
          rw [Real.div_rpow ha0 (le_of_lt htot), Real.div_rpow hs0 (le_of_lt htot), ← add_div,
            le_div_iff₀ (Real.rpow_pos_of_pos htot t), one_mul] at hsum
          exact hsum
    exact le_trans h2 (add_le_add_right (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) _)

private lemma arg_tendsto_zero_of_pos {L : ℝ} (hL : 0 < L) :
    Filter.Tendsto (fun n : ℕ => Complex.arg ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
  have hcont : ContinuousAt Complex.arg (L : ℂ) :=
    Complex.continuousAt_arg (Or.inl (by simpa using hL))
  have hargL : Complex.arg (L : ℂ) = 0 := Complex.arg_ofReal_of_nonneg (le_of_lt hL)
  rw [← hargL]
  have htend : Filter.Tendsto (fun n : ℕ => (L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)
      Filter.atTop (nhds (L : ℂ)) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)
        Filter.atTop (nhds ((L : ℂ) + (0 : ℂ) * Complex.I)) := by
      refine tendsto_const_nhds.add (Filter.Tendsto.mul ?_ tendsto_const_nhds)
      have hreal : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa using h1
  exact hcont.tendsto.comp htend

private lemma arg_tendsto_pi_of_neg {L : ℝ} (hL : 0 < L) :
    Filter.Tendsto (fun n : ℕ => Complex.arg (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I))
      Filter.atTop (nhds Real.pi) := by
  have h1 : ∀ n : ℕ,
      Complex.arg (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I) =
      Real.pi - Complex.arg ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I) := by
    intro n
    set ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    set z : ℂ := (L : ℂ) + (ε : ℂ) * Complex.I
    set w : ℂ := -(L : ℂ) + (ε : ℂ) * Complex.I
    have hzre : 0 < z.re := by simp [z, hL]
    have hzim : 0 < z.im := by simp [z, hε]
    have hwre : w.re < 0 := by simp [w, hL]
    have hwim : 0 < w.im := by simp [w, hε]
    have hcos_z : Real.cos z.arg = L / ‖z‖ := by
      rw [Complex.cos_arg (by intro h; rw [h] at hzre; simp at hzre)]; simp [z]
    have hsin_z : Real.sin z.arg = ε / ‖z‖ := by
      rw [Complex.sin_arg]; simp [z]
    have hnorm : ‖w‖ = ‖z‖ := by
      simp only [Complex.norm_def, Complex.normSq_apply, w, z]
      congr 1; simp
    have hcos_w : Real.cos w.arg = -L / ‖z‖ := by
      rw [Complex.cos_arg (by intro h; rw [h] at hwim; simp at hwim), hnorm]; simp [w]
    have hsin_w : Real.sin w.arg = ε / ‖z‖ := by
      rw [Complex.sin_arg, hnorm]; simp [w]
    have hz_pos : 0 < z.arg := by
      by_contra hle; push Not at hle
      have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt (Complex.neg_pi_lt_arg z))
      have : 0 < ε / ‖z‖ := div_pos hε (norm_pos_iff.mpr (by intro h; rw [h] at hzre; simp at hzre))
      linarith
    have hz_lt : z.arg < Real.pi := by
      rcases lt_or_eq_of_le (Complex.arg_le_pi z) with h | h
      · exact h
      · linarith [(Complex.arg_eq_pi_iff.mp h).2]
    have hw_pos : 0 < w.arg := by
      by_contra hle; push Not at hle
      have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt (Complex.neg_pi_lt_arg w))
      have : 0 < ε / ‖z‖ := div_pos hε (norm_pos_iff.mpr (by intro h; rw [h] at hzre; simp at hzre))
      linarith
    have hw_le : w.arg ≤ Real.pi := Complex.arg_le_pi w
    have harg_eq : w.arg = Real.pi - z.arg :=
      Real.injOn_cos ⟨le_of_lt hw_pos, hw_le⟩ ⟨by linarith, by linarith⟩
        (by rw [Real.cos_pi_sub, hcos_w, hcos_z]; ring)
    simpa [w, z, ε] using harg_eq
  simp_rw [h1]
  simpa using tendsto_const_nhds.sub (arg_tendsto_zero_of_pos hL)

private lemma disc_cauchyPower_nonneg {d : ℕ} (w x : Fin (d + 1) → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hwsum : ∑ r, w r = 1) (hx : ∀ r, x r ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (p : Polynomial ℝ) :
    let m : ℕ → ℝ := fun n => ∑ r, w r * (x r) ^ n
    0 ≤ ∑ k ∈ (p ^ 2).support, (p ^ 2).coeff k * powCoeff t m k := by
  intro m
  let q : Polynomial ℝ := p ^ 2
  let D : ℕ := q.natDegree
  let a : ℕ → ℝ := powCoeff t m
  let res : ℝ := ∑ k ∈ Finset.range (D + 1), q.coeff k * a k
  have hres_eq : res = ∑ k ∈ q.support, q.coeff k * a k := by
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
    · rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
  rw [← hres_eq]
  let R : ℝ := 1 + ∑ r, |x r|
  have hRpos : 0 < R := by
    have : 0 ≤ ∑ r, |x r| := Finset.sum_nonneg fun r _ => abs_nonneg _
    dsimp [R]; linarith
  have hRge1 : 1 ≤ R := by
    have : 0 ≤ ∑ r, |x r| := Finset.sum_nonneg fun r _ => abs_nonneg _
    dsimp [R]; linarith
  have hR : ∀ r, |x r| < R := by
    intro r
    have hle : |x r| ≤ ∑ j, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ r)
    dsimp [R]; linarith
  let L : ℝ := 4 * R
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hLge4 : 4 ≤ L := by dsimp [L]; linarith
  let r₀ : ℝ := (7 * R / 2)⁻¹
  have hr₀pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀lt : r₀ < (3 * R)⁻¹ := by
    dsimp [r₀]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hr₀inv_lt_L : r₀⁻¹ < L := by
    dsimp [L, r₀]; rw [inv_inv]; linarith
  have ⟨ha_summ, ha_sum⟩ := discG_hasSum w x hw hwsum t hR hRpos hr₀pos hr₀lt

  let tailCoeff : ℕ → ℕ → ℂ := fun k n =>
    if n = 0 then 0 else - (((a (k + n) / (n : ℝ) : ℝ) : ℂ))
  let tailF : ℕ → ℂ → ℂ := fun k u => ∑' n, tailCoeff k n * u ^ n
  have htail_summ : ∀ k, Summable (fun n => ‖tailCoeff k n‖ * r₀ ^ n) := by
    intro k
    rw [← summable_nat_add_iff 1]
    have hshift : Summable (fun j => ‖(a (k + (j + 1)) : ℂ)‖ * r₀ ^ (k + (j + 1))) :=
      ((summable_nat_add_iff (k + 1)).mpr ha_summ).congr fun j => by
        have : j + (k + 1) = k + (j + 1) := by omega
        rw [this]
    have hscaled := hshift.mul_left (r₀ ^ k)⁻¹
    refine hscaled.of_nonneg_of_le (fun j => by positivity) fun j => ?_
    simp only [tailCoeff, Nat.succ_ne_zero, ↓reduceIte, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_div]
    have hj1 : (1 : ℝ) ≤ |((j + 1 : ℕ) : ℝ)| := by
      rw [abs_of_pos (by positivity : (0 : ℝ) < (j + 1 : ℕ))]
      exact_mod_cast (by omega : 1 ≤ j + 1)
    have hdiv_le : |a (k + (j + 1))| / |((j + 1 : ℕ) : ℝ)| ≤ |a (k + (j + 1))| :=
      div_le_self (abs_nonneg _) hj1
    calc |a (k + (j + 1))| / |((j + 1 : ℕ) : ℝ)| * r₀ ^ (j + 1)
        ≤ |a (k + (j + 1))| * r₀ ^ (j + 1) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (r₀ ^ k)⁻¹ * (|a (k + (j + 1))| * r₀ ^ (k + (j + 1))) := by
          rw [pow_add]; field_simp [ne_of_gt (pow_pos hr₀pos k)]; ring
  let Φk : ℕ → ℂ → ℂ := fun k z =>
    (∑ n ∈ Finset.range k, (a n : ℂ) * z ^ (k - n) / ((k - n : ℕ) : ℂ)) + tailF k z⁻¹
  let Φ : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (D + 1), (q.coeff k : ℂ) * Φk k z
  let qC : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
  have hΦk_deriv : ∀ k (z : ℂ), r₀⁻¹ < ‖z‖ →
      HasDerivAt (Φk k) (z ^ k * (z⁻¹ * discG w x t z⁻¹) - (a k : ℂ) * z⁻¹) z := by
    intro k z hz
    have hzpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hr₀pos) hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
    have hzinv : ‖z⁻¹‖ < r₀ := by
      rw [norm_inv]
      exact (inv_lt_comm₀ hr₀pos hzpos).mp hz
    have hpoly : HasDerivAt (fun v : ℂ => ∑ n ∈ Finset.range k, (a n : ℂ) * v ^ (k - n) / ((k - n : ℕ) : ℂ))
        (∑ n ∈ Finset.range k, (a n : ℂ) * z ^ (k - n - 1)) z := by
      refine HasDerivAt.fun_sum fun n hn => ?_
      have hnk : n < k := Finset.mem_range.mp hn
      have hkn : (k - n : ℕ) ≠ 0 := by omega
      have hknC : ((k - n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hkn
      have hd := ((hasDerivAt_pow (k - n) z).const_mul (a n : ℂ)).div_const ((k - n : ℕ) : ℂ)
      convert hd using 1
      field_simp [hknC]
    have htail_d : HasDerivAt (fun v : ℂ => tailF k v⁻¹)
        ((∑' j : ℕ, (a (k + 1 + j) : ℂ) * (z⁻¹) ^ j) * (z ^ 2)⁻¹) z := by
      have hd1 := powerSeries_hasDerivAt hr₀pos (htail_summ k) hzinv
      have hd2 : HasDerivAt (fun v : ℂ => tailF k v⁻¹)
          ((∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * tailCoeff k (j + 1) * (z⁻¹) ^ j) * -(z ^ 2)⁻¹) z :=
        hd1.comp z (hasDerivAt_inv hz0)
      convert hd2 using 1
      have htsum : (∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * tailCoeff k (j + 1) * (z⁻¹) ^ j) =
          - ∑' j : ℕ, (a (k + 1 + j) : ℂ) * (z⁻¹) ^ j := by
        rw [← tsum_neg]
        congr 1; ext j
        simp only [tailCoeff, Nat.succ_ne_zero, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_natCast]
        have hjC : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have hidx : k + (j + 1) = k + 1 + j := by omega
        rw [hidx]
        field_simp [hjC]
      rw [htsum]; ring
    have hsum_split : z ^ k * (z⁻¹ * discG w x t z⁻¹) - (a k : ℂ) * z⁻¹ =
        (∑ n ∈ Finset.range k, (a n : ℂ) * z ^ (k - n - 1)) +
        (∑' j : ℕ, (a (k + 1 + j) : ℂ) * (z⁻¹) ^ j) * (z ^ 2)⁻¹ := by
      have hGs := ha_sum z⁻¹ hzinv
      have hGsum := hGs.summable
      have hsplit := hGsum.sum_add_tsum_nat_add (k + 1)
      rw [hGs.tsum_eq] at hsplit
      rw [← hsplit, Finset.sum_range_succ, mul_add, mul_add, mul_add, mul_add]
      have hterm1 : z ^ k * (z⁻¹ * ∑ n ∈ Finset.range k, (a n : ℂ) * (z⁻¹) ^ n) =
          ∑ n ∈ Finset.range k, (a n : ℂ) * z ^ (k - n - 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnk : n < k := Finset.mem_range.mp hn
        have hpow : z ^ k = z ^ (k - n - 1) * z * z ^ n := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [hpow, inv_pow]
        field_simp [hz0, pow_ne_zero n hz0]
      have hterm2 : z ^ k * (z⁻¹ * ((a k : ℂ) * (z⁻¹) ^ k)) = (a k : ℂ) * z⁻¹ := by
        rw [inv_pow]; field_simp [hz0, pow_ne_zero k hz0]
      have hterm3 : z ^ k * (z⁻¹ * ∑' j : ℕ, (a (j + (k + 1)) : ℂ) * (z⁻¹) ^ (j + (k + 1))) =
          (∑' j : ℕ, (a (k + 1 + j) : ℂ) * (z⁻¹) ^ j) * (z ^ 2)⁻¹ := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
        congr 1; ext j
        have hidx : j + (k + 1) = k + 1 + j := by omega
        rw [hidx, pow_add, pow_add, pow_one, inv_pow, inv_pow]
        field_simp [hz0, pow_ne_zero k hz0, pow_ne_zero j hz0]
      rw [hterm1, hterm2, hterm3]
      ring
    rw [hsum_split]
    exact hpoly.add htail_d
  have hΦ_deriv : ∀ z : ℂ, r₀⁻¹ < ‖z‖ →
      HasDerivAt Φ (Polynomial.eval z qC * (z⁻¹ * discG w x t z⁻¹) - (res : ℂ) * z⁻¹) z := by
    intro z hz
    have hd := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (D + 1)) =>
      (hΦk_deriv k z hz).const_mul (q.coeff k : ℂ)
    convert hd using 1
    have hqeval : Polynomial.eval z qC = ∑ k ∈ Finset.range (D + 1), (q.coeff k : ℂ) * z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (n := D + 1)]
      · refine Finset.sum_congr rfl fun k _ => by simp [qC]
      · have hdeg : qC.natDegree ≤ D := Polynomial.natDegree_map_le
        omega
    rw [hqeval, Finset.sum_mul]
    simp only [res, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hΦ_real : ∀ y : ℝ, r₀⁻¹ < |y| → (Φ (y : ℂ)).im = 0 := by
    intro y hy
    simp only [Φ, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
    have hΦk_im : (Φk k (y : ℂ)).im = 0 := by
      simp only [Φk, Complex.add_im, Complex.im_sum]
      have h1 : ∑ n ∈ Finset.range k, ((a n : ℂ) * (y : ℂ) ^ (k - n) / ((k - n : ℕ) : ℂ)).im = 0 := by
        refine Finset.sum_eq_zero fun n _ => ?_
        have : ((a n : ℂ) * (y : ℂ) ^ (k - n) / ((k - n : ℕ) : ℂ)) =
            (((a n * y ^ (k - n) / ((k - n : ℕ) : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
        rw [this, Complex.ofReal_im]
      have h2 : (tailF k (y : ℂ)⁻¹).im = 0 := by
        have hypos : 0 < |y| := lt_trans (inv_pos.mpr hr₀pos) hy
        have hyinv : ‖(y : ℂ)⁻¹‖ < r₀ := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
          exact (inv_lt_comm₀ hr₀pos hypos).mp hy
        have hsum_y : Summable (fun n => tailCoeff k n * ((y : ℂ)⁻¹) ^ n) :=
          Summable.of_norm ((htail_summ k).of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hyinv) n) (norm_nonneg _))
        dsimp only [tailF]
        rw [Complex.im_tsum hsum_y]
        have hzero : (fun n => (tailCoeff k n * ((y : ℂ)⁻¹) ^ n).im) = fun _ => (0 : ℝ) := by
          ext n
          cases n with
          | zero => simp [tailCoeff]
          | succ n =>
            have : tailCoeff k (n + 1) * ((y : ℂ)⁻¹) ^ (n + 1) =
                (((-(a (k + (n + 1)) / ((n + 1 : ℕ) : ℝ)) * (y⁻¹) ^ (n + 1) : ℝ) : ℂ)) := by
              simp only [tailCoeff, Nat.succ_ne_zero, ↓reduceIte]; push_cast; rfl
            rw [this, Complex.ofReal_im]
        rw [hzero, tsum_zero]
      rw [h1, h2, add_zero]
    rw [hΦk_im, mul_zero]
  have hΦ_cont_pos : ContinuousAt Φ (L : ℂ) :=
    (hΦ_deriv (L : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]; exact hr₀inv_lt_L)).continuousAt
  have hΦ_cont_neg : ContinuousAt Φ (-(L : ℂ)) :=
    (hΦ_deriv (-(L : ℂ)) (by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]; exact hr₀inv_lt_L)).continuousAt

  have hq_lip : ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (x_re ε : ℝ), x_re ∈ Set.Icc (-L) L → 0 < ε → ε ≤ 1 →
      ‖Polynomial.eval ((x_re : ℂ) + (ε : ℂ) * Complex.I) qC - Polynomial.eval (x_re : ℂ) qC‖ ≤ Cq * ε := by
    let K : Set ℂ := Metric.closedBall 0 (L + 1)
    have hK_cpt : IsCompact K := isCompact_closedBall 0 (L + 1)
    have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith)⟩
    have hcont_d : ContinuousOn (fun z : ℂ => ‖Polynomial.eval z (Polynomial.derivative qC)‖) K :=
      (Polynomial.derivative qC).continuous.norm.continuousOn
    rcases hK_cpt.exists_isMaxOn hK_ne hcont_d with ⟨z₀, _, hz₀⟩
    refine ⟨‖Polynomial.eval z₀ (Polynomial.derivative qC)‖, norm_nonneg _, fun x_re ε hx_re hε0 hε1 => ?_⟩
    have hconv : Convex ℝ K := convex_closedBall 0 (L + 1)
    have hmem1 : (x_re : ℂ) ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have : |x_re| ≤ L := abs_le.mpr hx_re
      linarith
    have hmem2 : (x_re : ℂ) + (ε : ℂ) * Complex.I ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖(x_re : ℂ) + (ε : ℂ) * Complex.I‖
          ≤ ‖(x_re : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x_re| + ε := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
        _ ≤ L + 1 := by linarith [abs_le.mpr hx_re]
    have hdiff : DifferentiableOn ℂ (fun z => Polynomial.eval z qC) K :=
      (Polynomial.differentiable qC).differentiableOn
    have hbound_d : ∀ z ∈ K, ‖deriv (fun z => Polynomial.eval z qC) z‖ ≤ ‖Polynomial.eval z₀ (Polynomial.derivative qC)‖ := by
      intro z hz
      rw [(qC.hasDerivAt z).deriv]
      exact hz₀ hz
    have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le (fun z _ => (Polynomial.differentiable qC z))
      hbound_d hmem1 hmem2
    have hdist : ‖((x_re : ℂ) + (ε : ℂ) * Complex.I) - (x_re : ℂ)‖ = ε := by
      simp [abs_of_pos hε0]
    rw [hdist] at hmvt
    exact hmvt
  rcases hq_lip with ⟨Cq, hCq0, hCq⟩

  let δ : Fin (d + 1) → ℝ := fun r => |x r| / 2
  have hδpos : ∀ r, 0 < δ r := fun r => half_pos (abs_pos.mpr (hx r))
  let B : ℝ → ℝ := fun y =>
    ∑ r, (w r) ^ t * ((δ r) ^ (-t) * |y| ^ (t - 1) + (δ r) ^ (t - 1) * |y - x r| ^ (-t))
  have habs_rpow_int : ∀ (s a b : ℝ), -1 < s →
      IntervalIntegrable (fun y : ℝ => |y| ^ s) MeasureTheory.volume a b := by
    intro s a b hs
    have h0_pos : ∀ c : ℝ, 0 ≤ c →
        IntervalIntegrable (fun y : ℝ => |y| ^ s) MeasureTheory.volume 0 c := by
      intro c hc
      refine (intervalIntegral.intervalIntegrable_rpow' (r := s) (a := 0) (b := c) hs).congr ?_
      intro y hy
      rw [Set.uIoc_of_le hc] at hy
      exact congrArg (· ^ s) (abs_of_nonneg (le_of_lt hy.1)).symm
    have h0_any : ∀ c : ℝ,
        IntervalIntegrable (fun y : ℝ => |y| ^ s) MeasureTheory.volume 0 c := by
      intro c
      by_cases hc : 0 ≤ c
      · exact h0_pos c hc
      · push Not at hc
        have h1 := IntervalIntegrable.comp_mul_left (h0_pos (-c) (by linarith)) (c := (-1 : ℝ))
        simpa [abs_neg] using h1
    exact (h0_any a).symm.trans (h0_any b)
  have hB_int : IntervalIntegrable B MeasureTheory.volume (-L) L := by
    have hsum : IntervalIntegrable (∑ r : Fin (d + 1), fun y : ℝ =>
        (w r) ^ t * ((δ r) ^ (-t) * |y| ^ (t - 1) + (δ r) ^ (t - 1) * |y - x r| ^ (-t)))
        MeasureTheory.volume (-L) L := by
      refine IntervalIntegrable.sum Finset.univ fun r _ => ?_
      refine IntervalIntegrable.const_mul (IntervalIntegrable.add ?_ ?_) _
      · exact IntervalIntegrable.const_mul (habs_rpow_int (t - 1) (-L) L (by linarith)) _
      · have hshift := IntervalIntegrable.comp_sub_right
          (habs_rpow_int (-t) (-L - x r) (L - x r) (by linarith)) (x r)
        have hshift' : IntervalIntegrable (fun y : ℝ => |y - x r| ^ (-t)) MeasureTheory.volume (-L) L := by
          simpa [sub_eq_add_neg] using hshift
        exact IntervalIntegrable.const_mul hshift' _
    have hBeq : B = ∑ r : Fin (d + 1), fun y : ℝ =>
        (w r) ^ t * ((δ r) ^ (-t) * |y| ^ (t - 1) + (δ r) ^ (t - 1) * |y - x r| ^ (-t)) := by
      ext y; simp [B, Finset.sum_apply]
    rw [hBeq]
    exact hsum
  have hHt_le_B : ∀ (y ε : ℝ), 0 < ε → y ≠ 0 → (∀ r, y ≠ x r) →
      ‖discHt w x t ((y : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ B y := by
    intro y ε hε hy0 hyx
    set z : ℂ := (y : ℂ) + (ε : ℂ) * Complex.I
    have hzim : 0 < z.im := by simp [z, hε]
    have hz0 : z ≠ 0 := by intro h; rw [h] at hzim; simp at hzim
    have hH0 : discH w x z ≠ 0 := by
      have hneg := discH_im_neg w x hw hwsum hzim
      intro h; rw [h] at hneg; simp at hneg
    have hnorm_Ht : ‖discHt w x t z‖ = ‖z‖ ^ (t - 1) * ‖discH w x z‖ ^ t := by
      unfold discHt
      rw [Complex.norm_exp]
      have hre : (((t - 1 : ℝ) : ℂ) * Complex.log z + (t : ℂ) * Complex.log (discH w x z)).re =
          (t - 1) * Real.log ‖z‖ + t * Real.log ‖discH w x z‖ := by
        simp [Complex.log_re]
      rw [hre, Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hz0),
        Real.rpow_def_of_pos (norm_pos_iff.mpr hH0)]
      ring_nf
    rw [hnorm_Ht]
    have hz_ge : |y| ≤ ‖z‖ := by
      have := Complex.abs_re_le_norm z
      simpa [z] using this
    have hz_rpow : ‖z‖ ^ (t - 1) ≤ |y| ^ (t - 1) :=
      Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy0) hz_ge (by linarith)
    have hH_le : ‖discH w x z‖ ≤ ∑ r, w r / |y - x r| := by
      calc ‖∑ r, (w r : ℂ) / (z - (x r : ℂ))‖
          ≤ ∑ r, ‖(w r : ℂ) / (z - (x r : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ r, w r / |y - x r| := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw r)]
            have hge : |y - x r| ≤ ‖z - (x r : ℂ)‖ := by
              have := Complex.abs_re_le_norm (z - (x r : ℂ))
              simpa [z] using this
            exact div_le_div_of_nonneg_left (hw r) (abs_pos.mpr (sub_ne_zero.mpr (hyx r))) hge
    have hH_rpow : ‖discH w x z‖ ^ t ≤ ∑ r, (w r) ^ t * |y - x r| ^ (-t) := by
      calc ‖discH w x z‖ ^ t
          ≤ (∑ r, w r / |y - x r|) ^ t :=
            Real.rpow_le_rpow (norm_nonneg _) hH_le (le_of_lt ht0)
        _ ≤ ∑ r, (w r / |y - x r|) ^ t :=
            rpow_sum_le_sum_rpow Finset.univ _ (fun r _ => div_nonneg (hw r) (abs_nonneg _)) ht0 ht1
        _ = ∑ r, (w r) ^ t * |y - x r| ^ (-t) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Real.div_rpow (hw r) (abs_nonneg _), Real.rpow_neg (abs_nonneg _), div_eq_mul_inv]
    calc ‖z‖ ^ (t - 1) * ‖discH w x z‖ ^ t
        ≤ |y| ^ (t - 1) * ∑ r, (w r) ^ t * |y - x r| ^ (-t) :=
          mul_le_mul hz_rpow hH_rpow (Real.rpow_nonneg (norm_nonneg _) t) (Real.rpow_nonneg (abs_nonneg y) _)
      _ = ∑ r, (w r) ^ t * (|y| ^ (t - 1) * |y - x r| ^ (-t)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ B y := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hw r) t)
          by_cases hcase : |y| < δ r
          · have hdist : δ r ≤ |y - x r| := by
              have htri := abs_sub_abs_le_abs_sub (x r) y
              rw [abs_sub_comm] at htri
              dsimp [δ] at hcase ⊢
              linarith
            have h1 : |y - x r| ^ (-t) ≤ (δ r) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos (hδpos r) hdist (by linarith)
            have h2 : |y| ^ (t - 1) * |y - x r| ^ (-t) ≤ (δ r) ^ (-t) * |y| ^ (t - 1) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg y) _)
            have h3 : 0 ≤ (δ r) ^ (t - 1) * |y - x r| ^ (-t) := by positivity
            linarith
          · push Not at hcase
            have h1 : |y| ^ (t - 1) ≤ (δ r) ^ (t - 1) :=
              Real.rpow_le_rpow_of_nonpos (hδpos r) hcase (by linarith)
            have h2 : |y| ^ (t - 1) * |y - x r| ^ (-t) ≤ (δ r) ^ (t - 1) * |y - x r| ^ (-t) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg _) _)
            have h3 : 0 ≤ (δ r) ^ (-t) * |y| ^ (t - 1) := by positivity
            linarith

  let M_int : ℝ := ∫ y in (-L)..L, B y
  have hcontour : ∀ n : ℕ,
      -(Cq * M_int * ((n + 2 : ℕ) : ℝ)⁻¹) ≤
        res * (Complex.arg (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I) -
               Complex.arg ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)) +
        (Φ (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I) -
         Φ ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)).im := by
    intro n
    set ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      exact inv_le_one_of_one_le₀ this
    have hεL : ε < L := lt_of_le_of_lt hε1 (by linarith)
    let f : ℂ → ℂ := fun z => Polynomial.eval z qC * discHt w x t z
    let Ψ : ℂ → ℂ := fun z => (res : ℂ) * Complex.log z + Φ z
    have hf_diff : DifferentiableOn ℂ f (Set.uIcc (-L) L ×ℂ Set.uIcc ε L) := by
      intro z hz
      have hzim : 0 < z.im := by
        have hmem := hz.2
        rw [Set.uIcc_of_le (le_of_lt hεL)] at hmem
        exact lt_of_lt_of_le hε0 hmem.1
      exact ((Polynomial.differentiable qC z).mul (discHt_differentiableAt w x hw hwsum t hzim)).differentiableWithinAt
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-L, ε⟩ ⟨L, L⟩
      (by simpa using hf_diff)
    simp only [smul_eq_mul] at hcg
    have hΨ_deriv : ∀ z : ℂ, 0 < z.im → r₀⁻¹ < ‖z‖ → HasDerivAt Ψ (f z) z := by
      intro z hzim hznorm
      have hzslit : z ∈ Complex.slitPlane := Or.inr (ne_of_gt hzim)
      have hd := ((Complex.hasDerivAt_log hzslit).const_mul (res : ℂ)).add (hΦ_deriv z hznorm)
      convert hd using 1
      simp only [f, discHt_eq_inv_mul_G w x hw hwsum t hzim]
      ring

    have htop : (∫ y : ℝ in (-L)..L, f ((y : ℂ) + (L : ℂ) * Complex.I)) =
        Ψ ((L : ℂ) + (L : ℂ) * Complex.I) - Ψ (-(L : ℂ) + (L : ℂ) * Complex.I) := by
      have hd : ∀ y ∈ Set.uIcc (-L) L,
          HasDerivAt (fun s : ℝ => Ψ ((s : ℂ) + (L : ℂ) * Complex.I)) (f ((y : ℂ) + (L : ℂ) * Complex.I)) y := by
        intro y _
        have hzim : 0 < ((y : ℂ) + (L : ℂ) * Complex.I).im := by simp [hLpos]
        have hznorm : r₀⁻¹ < ‖(y : ℂ) + (L : ℂ) * Complex.I‖ := by
          have : L ≤ ‖(y : ℂ) + (L : ℂ) * Complex.I‖ := by
            have := Complex.abs_im_le_norm ((y : ℂ) + (L : ℂ) * Complex.I)
            simpa [abs_of_pos hLpos] using this
          linarith
        have hline : HasDerivAt (fun s : ℝ => (s : ℂ) + (L : ℂ) * Complex.I) 1 y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).add_const ((L : ℂ) * Complex.I)
        have hcomp := (hΨ_deriv _ hzim hznorm).scomp y hline
        simpa [Function.comp_def] using hcomp
      have hcont : ContinuousOn (fun s : ℝ => f ((s : ℂ) + (L : ℂ) * Complex.I)) (Set.uIcc (-L) L) := by
        refine (hf_diff.continuousOn).comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun s hs => ?_
        exact ⟨by simpa using hs, by rw [Set.uIcc_of_le (le_of_lt hεL)]; simp [le_of_lt hεL]⟩
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    have hright : Complex.I * (∫ y : ℝ in ε..L, f ((L : ℂ) + (y : ℂ) * Complex.I)) =
        Ψ ((L : ℂ) + (L : ℂ) * Complex.I) - Ψ ((L : ℂ) + (ε : ℂ) * Complex.I) := by
      have hd : ∀ y ∈ Set.uIcc ε L,
          HasDerivAt (fun s : ℝ => Ψ ((L : ℂ) + (s : ℂ) * Complex.I)) (Complex.I * f ((L : ℂ) + (y : ℂ) * Complex.I)) y := by
        intro y hy
        rw [Set.uIcc_of_le (le_of_lt hεL)] at hy
        have hzim : 0 < ((L : ℂ) + (y : ℂ) * Complex.I).im := by simp; linarith [hy.1]
        have hznorm : r₀⁻¹ < ‖(L : ℂ) + (y : ℂ) * Complex.I‖ := by
          have : L ≤ ‖(L : ℂ) + (y : ℂ) * Complex.I‖ := by
            have := Complex.abs_re_le_norm ((L : ℂ) + (y : ℂ) * Complex.I)
            simpa [abs_of_pos hLpos] using this
          linarith
        have hline : HasDerivAt (fun s : ℝ => (L : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
          have h1 := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (L : ℂ)
          simpa using h1
        have hcomp := (hΨ_deriv _ hzim hznorm).scomp y hline
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      have hcont : ContinuousOn (fun s : ℝ => Complex.I * f ((L : ℂ) + (s : ℂ) * Complex.I)) (Set.uIcc ε L) := by
        refine continuousOn_const.mul ((hf_diff.continuousOn).comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun s hs => ?_)
        exact ⟨by rw [Set.uIcc_of_le (by linarith : -L ≤ L)]; simp [le_of_lt hLpos], by simpa using hs⟩
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    have hleft : Complex.I * (∫ y : ℝ in ε..L, f (-(L : ℂ) + (y : ℂ) * Complex.I)) =
        Ψ (-(L : ℂ) + (L : ℂ) * Complex.I) - Ψ (-(L : ℂ) + (ε : ℂ) * Complex.I) := by
      have hd : ∀ y ∈ Set.uIcc ε L,
          HasDerivAt (fun s : ℝ => Ψ (-(L : ℂ) + (s : ℂ) * Complex.I)) (Complex.I * f (-(L : ℂ) + (y : ℂ) * Complex.I)) y := by
        intro y hy
        rw [Set.uIcc_of_le (le_of_lt hεL)] at hy
        have hzim : 0 < (-(L : ℂ) + (y : ℂ) * Complex.I).im := by simp; linarith [hy.1]
        have hznorm : r₀⁻¹ < ‖-(L : ℂ) + (y : ℂ) * Complex.I‖ := by
          have : L ≤ ‖-(L : ℂ) + (y : ℂ) * Complex.I‖ := by
            have := Complex.abs_re_le_norm (-(L : ℂ) + (y : ℂ) * Complex.I)
            simpa [abs_of_pos hLpos] using this
          linarith
        have hline : HasDerivAt (fun s : ℝ => -(L : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
          have h1 := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (-(L : ℂ))
          simpa using h1
        have hcomp := (hΨ_deriv _ hzim hznorm).scomp y hline
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      have hcont : ContinuousOn (fun s : ℝ => Complex.I * f (-(L : ℂ) + (s : ℂ) * Complex.I)) (Set.uIcc ε L) := by
        refine continuousOn_const.mul ((hf_diff.continuousOn).comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun s hs => ?_)
        exact ⟨by rw [Set.uIcc_of_le (by linarith : -L ≤ L)]; simp [le_of_lt hLpos], by simpa using hs⟩
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    have hbot_eq : -(∫ y : ℝ in (-L)..L, f ((y : ℂ) + (ε : ℂ) * Complex.I)) =
        Ψ (-(L : ℂ) + (ε : ℂ) * Complex.I) - Ψ ((L : ℂ) + (ε : ℂ) * Complex.I) := by
      have hleft' : Complex.I * (∫ y : ℝ in ε..L, f (↑(-L) + ↑y * Complex.I)) =
          Ψ (-(L : ℂ) + (L : ℂ) * Complex.I) - Ψ (-(L : ℂ) + (ε : ℂ) * Complex.I) := by
        simpa using hleft
      rw [htop, hright, hleft'] at hcg
      linear_combination -hcg
    have hbot_cont : ContinuousOn (fun y : ℝ => f ((y : ℂ) + (ε : ℂ) * Complex.I)) (Set.uIcc (-L) L) := by
      refine (hf_diff.continuousOn).comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun s hs => ?_
      exact ⟨by simpa using hs, by rw [Set.uIcc_of_le (le_of_lt hεL)]; simp [le_of_lt hεL]⟩
    have hbot_im : (-(∫ y : ℝ in (-L)..L, f ((y : ℂ) + (ε : ℂ) * Complex.I))).im =
        -(∫ y : ℝ in (-L)..L, (f ((y : ℂ) + (ε : ℂ) * Complex.I)).im) := by
      rw [Complex.neg_im]
      congr 1
      have hbot_int : IntervalIntegrable (fun y : ℝ => f ((y : ℂ) + (ε : ℂ) * Complex.I)) MeasureTheory.volume (-L) L :=
        hbot_cont.intervalIntegrable
      have hcomm := Complex.imCLM.intervalIntegral_comp_comm hbot_int
      simpa using hcomm.symm
    have hrhs_im : (Ψ (-(L : ℂ) + (ε : ℂ) * Complex.I) - Ψ ((L : ℂ) + (ε : ℂ) * Complex.I)).im =
        res * (Complex.arg (-(L : ℂ) + (ε : ℂ) * Complex.I) - Complex.arg ((L : ℂ) + (ε : ℂ) * Complex.I)) +
        (Φ (-(L : ℂ) + (ε : ℂ) * Complex.I) - Φ ((L : ℂ) + (ε : ℂ) * Complex.I)).im := by
      simp only [Ψ, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
      ring
    have heq_im : -(∫ y : ℝ in (-L)..L, (f ((y : ℂ) + (ε : ℂ) * Complex.I)).im) =
        res * (Complex.arg (-(L : ℂ) + (ε : ℂ) * Complex.I) - Complex.arg ((L : ℂ) + (ε : ℂ) * Complex.I)) +
        (Φ (-(L : ℂ) + (ε : ℂ) * Complex.I) - Φ ((L : ℂ) + (ε : ℂ) * Complex.I)).im := by
      rw [← hbot_im, hbot_eq, hrhs_im]
    have hgoal_ε : -(Cq * M_int * ε) ≤
        res * (Complex.arg (-(L : ℂ) + (ε : ℂ) * Complex.I) - Complex.arg ((L : ℂ) + (ε : ℂ) * Complex.I)) +
        (Φ (-(L : ℂ) + (ε : ℂ) * Complex.I) - Φ ((L : ℂ) + (ε : ℂ) * Complex.I)).im := by
      rw [← heq_im]
      have hlow : (∫ y : ℝ in (-L)..L, (f ((y : ℂ) + (ε : ℂ) * Complex.I)).im) ≤ Cq * M_int * ε := by
        have hfin_ae : (fun y : ℝ => (f ((y : ℂ) + (ε : ℂ) * Complex.I)).im) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (-L) L)]
            (fun y : ℝ => Cq * ε * B y) := by
          change ∀ᵐ (y : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc (-L) L),
            (f ((y : ℂ) + (ε : ℂ) * Complex.I)).im ≤ Cq * ε * B y
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
          have hbad : ({(0 : ℝ)} ∪ (Finset.univ.image x : Set ℝ)).Countable :=
            (Set.countable_singleton 0).union (Finset.countable_toSet _)
          have hbad_zero : MeasureTheory.volume ({(0 : ℝ)} ∪ (Finset.univ.image x : Set ℝ)) = 0 :=
            hbad.measure_zero MeasureTheory.volume
          filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hbad_zero] with y hy hyIcc
          have hy0 : y ≠ 0 := fun h => hy (Or.inl h)
          have hyx : ∀ r, y ≠ x r := fun r h => hy (Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h.symm⟩)))
          have hsplit : f ((y : ℂ) + (ε : ℂ) * Complex.I) =
              Polynomial.eval (y : ℂ) qC * discHt w x t ((y : ℂ) + (ε : ℂ) * Complex.I) +
              (Polynomial.eval ((y : ℂ) + (ε : ℂ) * Complex.I) qC - Polynomial.eval (y : ℂ) qC) *
                discHt w x t ((y : ℂ) + (ε : ℂ) * Complex.I) := by
            simp only [f]; ring
          rw [hsplit, Complex.add_im]
          have hqreal : Polynomial.eval (y : ℂ) qC = (((Polynomial.eval y p) ^ 2 : ℝ) : ℂ) := by
            have h1 : Polynomial.eval ((algebraMap ℝ ℂ) y) (Polynomial.map (algebraMap ℝ ℂ) q) =
                (algebraMap ℝ ℂ) (Polynomial.eval y q) := Polynomial.eval_map_apply (algebraMap ℝ ℂ) y
            simpa [qC, q] using h1
          have hterm1 : (Polynomial.eval (y : ℂ) qC * discHt w x t ((y : ℂ) + (ε : ℂ) * Complex.I)).im ≤ 0 := by
            rw [hqreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            have hneg := discHt_im_neg w x hw hwsum ht0 ht1 (z := (y : ℂ) + (ε : ℂ) * Complex.I) (by simp [hε0])
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hneg)
          have hterm2 : ((Polynomial.eval ((y : ℂ) + (ε : ℂ) * Complex.I) qC - Polynomial.eval (y : ℂ) qC) *
              discHt w x t ((y : ℂ) + (ε : ℂ) * Complex.I)).im ≤ Cq * ε * B y := by
            calc _ ≤ ‖(Polynomial.eval ((y : ℂ) + (ε : ℂ) * Complex.I) qC - Polynomial.eval (y : ℂ) qC) *
                      discHt w x t ((y : ℂ) + (ε : ℂ) * Complex.I)‖ :=
                  le_trans (le_abs_self _) (Complex.abs_im_le_norm _)
              _ = ‖Polynomial.eval ((y : ℂ) + (ε : ℂ) * Complex.I) qC - Polynomial.eval (y : ℂ) qC‖ *
                  ‖discHt w x t ((y : ℂ) + (ε : ℂ) * Complex.I)‖ := norm_mul _ _
              _ ≤ (Cq * ε) * B y :=
                  mul_le_mul (hCq y ε hyIcc hε0 hε1) (hHt_le_B y ε hε0 hy0 hyx) (norm_nonneg _) (by positivity)
          linarith
        have him_int : IntervalIntegrable (fun y : ℝ => (f ((y : ℂ) + (ε : ℂ) * Complex.I)).im) MeasureTheory.volume (-L) L :=
          (Complex.continuous_im.comp_continuousOn hbot_cont).intervalIntegrable
        have hle := intervalIntegral.integral_mono_ae_restrict (by linarith : -L ≤ L) him_int (hB_int.const_mul (Cq * ε)) hfin_ae
        rw [intervalIntegral.integral_const_mul] at hle
        have : Cq * ε * M_int = Cq * M_int * ε := by ring
        linarith
      linarith
    simpa [ε] using hgoal_ε
  have hlhs_tend : Filter.Tendsto (fun n : ℕ => -(Cq * M_int * ((n + 2 : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
    simpa using (tendsto_const_nhds.mul hinv).neg
  have hrhs_tend : Filter.Tendsto (fun n : ℕ =>
      res * (Complex.arg (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I) -
             Complex.arg ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)) +
      (Φ (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I) -
       Φ ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)).im)
      Filter.atTop (nhds (res * Real.pi)) := by
    have harg : Filter.Tendsto (fun n : ℕ =>
        res * (Complex.arg (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I) -
               Complex.arg ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)))
        Filter.atTop (nhds (res * (Real.pi - 0))) :=
      tendsto_const_nhds.mul ((arg_tendsto_pi_of_neg hLpos).sub (arg_tendsto_zero_of_pos hLpos))
    have hinvC : Filter.Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ)) Filter.atTop (nhds (0 : ℂ)) := by
      have hinv : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hinv
    have hΦ_neg : Filter.Tendsto (fun n : ℕ => Φ (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I))
        Filter.atTop (nhds (Φ (-(L : ℂ)))) := by
      have ht : Filter.Tendsto (fun n : ℕ => -(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)
          Filter.atTop (nhds (-(L : ℂ))) := by
        simpa using tendsto_const_nhds.add (hinvC.mul tendsto_const_nhds)
      exact hΦ_cont_neg.tendsto.comp ht
    have hΦ_pos : Filter.Tendsto (fun n : ℕ => Φ ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I))
        Filter.atTop (nhds (Φ (L : ℂ))) := by
      have ht : Filter.Tendsto (fun n : ℕ => (L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)
          Filter.atTop (nhds (L : ℂ)) := by
        simpa using tendsto_const_nhds.add (hinvC.mul tendsto_const_nhds)
      exact hΦ_cont_pos.tendsto.comp ht
    have hΦ_im : Filter.Tendsto (fun n : ℕ =>
        (Φ (-(L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I) -
         Φ ((L : ℂ) + (((n + 2 : ℕ) : ℝ)⁻¹ : ℂ) * Complex.I)).im)
        Filter.atTop (nhds 0) := by
      have h0 : (Φ (-(L : ℂ)) - Φ (L : ℂ)).im = 0 := by
        rw [Complex.sub_im]
        have h1 : (Φ (-(L : ℂ))).im = 0 := by
          have := hΦ_real (-L) (by rw [abs_neg, abs_of_pos hLpos]; exact hr₀inv_lt_L)
          simpa using this
        have h2 : (Φ (L : ℂ)).im = 0 := hΦ_real L (by rw [abs_of_pos hLpos]; exact hr₀inv_lt_L)
        rw [h1, h2, sub_self]
      rw [← h0]
      exact (Complex.continuous_im.tendsto _).comp (hΦ_neg.sub hΦ_pos)
    simpa [sub_zero, add_zero] using harg.add hΦ_im
  have hpi : 0 ≤ res * Real.pi := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.Eventually.of_forall hcontour)
  exact nonneg_of_mul_nonneg_left hpi Real.pi_pos

private lemma constr_monomials_apply (f : ℕ → ℝ) (q : Polynomial ℝ) :
    ((Polynomial.basisMonomials ℝ).constr ℝ f) q = ∑ k ∈ q.support, q.coeff k * f k := by
  conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hbm : Polynomial.monomial k (1 : ℝ) = (Polynomial.basisMonomials ℝ) k :=
    (congr_fun (Polynomial.coe_basisMonomials ℝ) k).symm
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.monomial_one_right_eq_X_pow,
    hbm, map_smul, Module.Basis.constr_basis, smul_eq_mul]

private noncomputable def evalPowPoly (t : ℝ) (N : ℕ) (q : Polynomial ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ k ∈ q.support, q.coeff k *
    powCoeff t (fun n => if h0 : n = 0 then 1 else if h : n ≤ N then v ⟨n - 1, by omega⟩ else 0) k

private lemma pos_functional_cauchyPower_nonneg (u : Polynomial ℝ →ₗ[ℝ] ℝ)
    (hu1 : u 1 = 1) (hupos : ∀ q : Polynomial ℝ, 0 ≤ u (q ^ 2))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (p : Polynomial ℝ) :
    0 ≤ ∑ k ∈ (p ^ 2).support, (p ^ 2).coeff k * powCoeff t (fun n => u (Polynomial.X ^ n)) k := by
  let d : ℕ := p.natDegree
  let N : ℕ := 2 * d
  let q : Polynomial ℝ := p ^ 2
  have hqdeg : ∀ k ∈ q.support, k ≤ N := by
    intro k hk
    have hle := Polynomial.le_natDegree_of_mem_supp k hk
    have hdeg2 : q.natDegree ≤ 2 * d := by
      calc (p ^ 2).natDegree ≤ 2 * p.natDegree := Polynomial.natDegree_pow_le
        _ = 2 * d := rfl
    omega
  have hF_cont : Continuous (evalPowPoly t N q) := by
    unfold evalPowPoly
    refine continuous_finsetSum _ fun k hk => ?_
    exact continuous_const.mul (continuous_powCoeff t N k (hqdeg k hk))
  have hF_eq : ∀ m : ℕ → ℝ, m 0 = 1 →
      (∑ k ∈ q.support, q.coeff k * powCoeff t m k) =
      evalPowPoly t N q (fun i : Fin N => m ((i : ℕ) + 1)) := by
    intro m hm0
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    refine powCoeff_congr t m _ hm0 N (fun j hj => ?_) k (hqdeg k hk)
    by_cases hj0 : j = 0
    · simp [hj0, hm0]
    · simp only [hj0, ↓reduceDIte, hj]
      congr 1; omega
  let u₀ : Polynomial ℝ → ℝ := fun r =>
    ((d + 2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (d + 2), Polynomial.eval (((j : ℕ) + 1 : ℕ) : ℝ) r
  have hu₀_one : u₀ 1 = 1 := by
    simp only [u₀, Polynomial.eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)
  have hu₀_pos : ∀ v : Fin (d + 1) → ℝ, v ≠ 0 →
      0 < ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * u₀ (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) := by
    intro v hv
    let P : Polynomial ℝ := ∑ i : Fin (d + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
    have hPne : P ≠ 0 := by
      intro h0
      apply hv; ext i
      have hcoeff := congrArg (fun r => Polynomial.coeff r (i : ℕ)) h0
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
      have hsum : ∑ x : Fin (d + 1), (if (i : ℕ) = (x : ℕ) then v x else 0) = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Fin.val_ne_iff.mpr hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at hcoeff
      exact hcoeff
    have hPdeg : P.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      calc (Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).natDegree
          ≤ (Polynomial.X ^ (i : ℕ) : Polynomial ℝ).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ = (i : ℕ) := Polynomial.natDegree_X_pow _
        _ ≤ d := Nat.lt_succ_iff.mp i.2
    have heval_eq : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * u₀ (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) =
        u₀ (P ^ 2) := by
      simp only [u₀, sq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Finset.mul_sum]
      have hswap : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          ∑ k : Fin (d + 2), ((d + 2 : ℕ) : ℝ)⁻¹ * (v i * v j * (((k : ℕ) + 1 : ℕ) : ℝ) ^ ((i : ℕ) + (j : ℕ))) =
          ∑ k : Fin (d + 2), ((d + 2 : ℕ) : ℝ)⁻¹ * (Polynomial.eval (((k : ℕ) + 1 : ℕ) : ℝ) P *
            Polynomial.eval (((k : ℕ) + 1 : ℕ) : ℝ) P) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      convert hswap using 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heval_eq]
    have hex : ∃ k : Fin (d + 2), Polynomial.eval (((k : ℕ) + 1 : ℕ) : ℝ) P ≠ 0 := by
      by_contra hall
      push Not at hall
      let S : Finset ℝ := Finset.univ.image (fun k : Fin (d + 2) => (((k : ℕ) + 1 : ℕ) : ℝ))
      have hScard : S.card = d + 2 := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          dsimp only at hab
          have : (a : ℕ) + 1 = (b : ℕ) + 1 := by exact_mod_cast hab
          exact Fin.ext (by omega)
      have hsub : S.val ⊆ P.roots := by
        intro r hr
        rw [Finset.mem_val] at hr
        rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
        exact (Polynomial.mem_roots hPne).mpr (hall k)
      have hle := Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
      have hroots := Polynomial.card_roots' P
      rw [Finset.card_def] at hScard
      omega
    rcases hex with ⟨k₀, hk₀⟩
    refine mul_pos (by positivity) ?_
    refine Finset.sum_pos' (fun k _ => by simp [sq_nonneg]) ⟨k₀, Finset.mem_univ _, ?_⟩
    simpa [sq] using mul_self_pos.mpr hk₀
  have hstep : ∀ n : ℕ,
      let ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
      let mn : ℕ → ℝ := fun k => (1 - ε) * u (Polynomial.X ^ k) + ε * u₀ (Polynomial.X ^ k)
      0 ≤ evalPowPoly t N q (fun i : Fin N => mn ((i : ℕ) + 1)) := by
    intro n
    set ε : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      have : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
      exact inv_lt_one_of_one_lt₀ this
    let mn : ℕ → ℝ := fun k => (1 - ε) * u (Polynomial.X ^ k) + ε * u₀ (Polynomial.X ^ k)
    have hmn0 : mn 0 = 1 := by
      simp only [mn, pow_zero, hu1, hu₀_one]; ring
    have hmn_pos : ∀ v : Fin (d + 1) → ℝ, v ≠ 0 →
        0 < ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * mn ((i : ℕ) + (j : ℕ)) := by
      intro v hv
      have hu_nonneg : 0 ≤ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * u (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) := by
        let P : Polynomial ℝ := ∑ i : Fin (d + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
        have hPsq : u (P ^ 2) = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * u (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) := by
          rw [sq]
          simp only [P, Finset.sum_mul, Finset.mul_sum, map_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hterm : Polynomial.C (v i) * Polynomial.X ^ (i : ℕ) * (Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)) =
              (v i * v j) • (Polynomial.X ^ ((i : ℕ) + (j : ℕ)) : Polynomial ℝ) := by
            rw [Polynomial.smul_eq_C_mul, map_mul, pow_add]; ring
          rw [hterm, map_smul, smul_eq_mul]
        rw [← hPsq]
        exact hupos P
      have hu0_pos := hu₀_pos v hv
      have hsplit : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * mn ((i : ℕ) + (j : ℕ)) =
          (1 - ε) * (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * u (Polynomial.X ^ ((i : ℕ) + (j : ℕ)))) +
          ε * (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), v i * v j * u₀ (Polynomial.X ^ ((i : ℕ) + (j : ℕ)))) := by
        simp only [mn, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - ε) hu_nonneg, mul_pos hε0 hu0_pos]
    rcases hankel_posDef_quadrature d mn hmn0 hmn_pos with ⟨w, x, hw, hwsum, hquad⟩
    have hshift_nonneg : ∀ δ : ℝ, (∀ r, x r + δ ≠ 0) →
        0 ≤ evalPowPoly t N q (fun i : Fin N => ∑ r, w r * (x r + δ) ^ ((i : ℕ) + 1)) := by
      intro δ hδ
      have hdisc := disc_cauchyPower_nonneg w (fun r => x r + δ) hw hwsum hδ ht0 ht1 p
      dsimp only at hdisc
      have hm0' : (∑ r, w r * (x r + δ) ^ 0) = 1 := by simp [hwsum]
      rw [hF_eq _ hm0'] at hdisc
      exact hdisc
    have hex_seq : ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧ ∀ k r, x r + δ k ≠ 0 := by
      let bad : Set ℝ := Finset.univ.image (fun r : Fin (d + 1) => -(x r))
      have hbad_fin : bad.Finite := Finset.finite_toSet _
      have hchoose : ∀ k : ℕ, ∃ y ∈ Set.Ioo (0 : ℝ) (((k + 1 : ℕ) : ℝ)⁻¹), y ∉ bad := by
        intro k
        have hinf : (Set.Ioo (0 : ℝ) (((k + 1 : ℕ) : ℝ)⁻¹)).Infinite :=
          Set.Ioo_infinite (by positivity)
        exact (hinf.sdiff hbad_fin).nonempty
      choose δ hδ_mem hδ_not using hchoose
      refine ⟨δ, ?_, fun k r h0 => hδ_not k ?_⟩
      · refine squeeze_zero (fun k => le_of_lt (hδ_mem k).1) (fun k => le_of_lt (hδ_mem k).2) ?_
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by linarith⟩)
    rcases hex_seq with ⟨δ, hδ_tend, hδ_ne⟩
    have hvec_tend : Filter.Tendsto (fun k : ℕ => fun i : Fin N => ∑ r, w r * (x r + δ k) ^ ((i : ℕ) + 1))
        Filter.atTop (nhds (fun i : Fin N => mn ((i : ℕ) + 1))) := by
      rw [tendsto_pi_nhds]
      intro i
      have hlim : ∑ r, w r * (x r + 0) ^ ((i : ℕ) + 1) = mn ((i : ℕ) + 1) := by
        simp only [add_zero]
        exact hquad ((i : ℕ) + 1) (by omega)
      rw [← hlim]
      refine tendsto_finsetSum _ fun r _ => ?_
      exact tendsto_const_nhds.mul ((tendsto_const_nhds.add hδ_tend).pow _)
    have hFt : Filter.Tendsto (fun k => evalPowPoly t N q (fun i : Fin N => ∑ r, w r * (x r + δ k) ^ ((i : ℕ) + 1)))
        Filter.atTop (nhds (evalPowPoly t N q (fun i : Fin N => mn ((i : ℕ) + 1)))) :=
      (hF_cont.tendsto _).comp hvec_tend
    exact ge_of_tendsto hFt (Filter.Eventually.of_forall fun k => hshift_nonneg (δ k) (hδ_ne k))
  have hu_tend : Filter.Tendsto (fun n : ℕ => fun i : Fin N =>
      (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * u (Polynomial.X ^ ((i : ℕ) + 1)) +
      ((n + 2 : ℕ) : ℝ)⁻¹ * u₀ (Polynomial.X ^ ((i : ℕ) + 1)))
      Filter.atTop (nhds (fun i : Fin N => u (Polynomial.X ^ ((i : ℕ) + 1)))) := by
    rw [tendsto_pi_nhds]
    intro i
    have hinv : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (tendsto_const_nhds (x := u (Polynomial.X ^ ((i : ℕ) + 1))))
    have h2 := hinv.mul (tendsto_const_nhds (x := u₀ (Polynomial.X ^ ((i : ℕ) + 1))))
    simpa using h1.add h2
  have hm0 : u (Polynomial.X ^ 0) = 1 := by simp [hu1]
  rw [hF_eq _ hm0]
  have hFt : Filter.Tendsto (fun n => evalPowPoly t N q (fun i : Fin N =>
        (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * u (Polynomial.X ^ ((i : ℕ) + 1)) +
        ((n + 2 : ℕ) : ℝ)⁻¹ * u₀ (Polynomial.X ^ ((i : ℕ) + 1))))
      Filter.atTop (nhds (evalPowPoly t N q (fun i : Fin N => u (Polynomial.X ^ ((i : ℕ) + 1))))) :=
    (hF_cont.tendsto _).comp hu_tend
  exact ge_of_tendsto hFt (Filter.Eventually.of_forall hstep)

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro w hw1 a b c ha hc hab hbc
  have hb0 : 0 ≤ b := le_trans ha.1 hab
  refine ⟨hb0, fun p => ?_⟩
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · rw [constr_monomials_apply]
    have h0s : PowerSeries.HasSubst (0 : PowerSeries ℝ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    have hexp0 : (PowerSeries.exp ℝ).subst ((0 : ℝ) • PowerSeries.logOf (PowerSeries.mk fun n => w (Polynomial.X ^ n))) = 1 := by
      rw [zero_smul]
      ext n
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff,
          constantCoeff_subst_exp 0 (by simp), map_one]
      | succ n =>
        rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
        change MvPowerSeries.coeff (Finsupp.single () (n + 1)) ((PowerSeries.exp ℝ).subst 0) = 0
        rw [PowerSeries.coeff_subst h0s]
        refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
        cases d with
        | zero =>
          have hne : Finsupp.single () (n + 1) ≠ (0 : Unit →₀ ℕ) := by
            intro h; have := congrArg (fun f => f ()) h; simp at this
          simp only [pow_zero, MvPowerSeries.coeff_one, hne, ↓reduceIte, smul_zero]
        | succ d =>
          rw [zero_pow (Nat.succ_ne_zero d), map_zero, smul_zero]
    rw [hexp0]
    have hsum : ∑ k ∈ (p ^ 2).support, (p ^ 2).coeff k * PowerSeries.coeff k (1 : PowerSeries ℝ) =
        (p ^ 2).coeff 0 := by
      by_cases h0 : 0 ∈ (p ^ 2).support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0; simp [PowerSeries.coeff_one, hk0]
        · intro h; exact absurd h0 h
      · rw [Polynomial.notMem_support_iff.mp h0]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk0 : k ≠ 0 := fun h => h0 (h ▸ hk)
        simp [PowerSeries.coeff_one, hk0]
    rw [hsum, sq, Polynomial.mul_coeff_zero]
    exact mul_self_nonneg _
  · rcases eq_or_lt_of_le hbc with rfl | hbltc
    · exact hc.2 p
    · have hcpos : 0 < c := lt_trans hbpos hbltc
      let M : PowerSeries ℝ := PowerSeries.mk (fun n => w (Polynomial.X ^ n))
      have hM0 : PowerSeries.constantCoeff M = 1 := by
        rw [PowerSeries.constantCoeff_mk]; simp [hw1]
      let u : Polynomial ℝ →ₗ[ℝ] ℝ :=
        (Polynomial.basisMonomials ℝ).constr ℝ
          (fun n => PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (c • PowerSeries.logOf M)))
      have huX : ∀ n : ℕ, u (Polynomial.X ^ n) =
          PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (c • PowerSeries.logOf M)) := by
        intro n
        change ((Polynomial.basisMonomials ℝ).constr ℝ _) (Polynomial.X ^ n) = _
        have hbm : Polynomial.monomial n (1 : ℝ) = (Polynomial.basisMonomials ℝ) n :=
          (congr_fun (Polynomial.coe_basisMonomials ℝ) n).symm
        rw [← Polynomial.monomial_one_right_eq_X_pow, hbm, Module.Basis.constr_basis]
      have hu1 : u 1 = 1 := by
        have h := huX 0
        simp only [pow_zero] at h
        rw [h, PowerSeries.coeff_zero_eq_constantCoeff]
        exact constantCoeff_subst_exp _ (by simp [PowerSeries.constantCoeff_logOf hM0])
      have hupos : ∀ q : Polynomial ℝ, 0 ≤ u (q ^ 2) := hc.2
      have hMu : PowerSeries.mk (fun n => u (Polynomial.X ^ n)) =
          (PowerSeries.exp ℝ).subst (c • PowerSeries.logOf M) := by
        ext n; rw [PowerSeries.coeff_mk, huX n]
      let t : ℝ := b / c
      have ht0 : 0 < t := div_pos hbpos hcpos
      have ht1 : t < 1 := (div_lt_one hcpos).mpr hbltc
      have hlogMu : PowerSeries.logOf (PowerSeries.mk (fun n => u (Polynomial.X ^ n))) =
          c • PowerSeries.logOf M := by
        rw [hMu]
        exact logOf_subst_exp _ (by simp [PowerSeries.constantCoeff_logOf hM0])
      have hsmul : t • PowerSeries.logOf (PowerSeries.mk (fun n => u (Polynomial.X ^ n))) =
          b • PowerSeries.logOf M := by
        rw [hlogMu, smul_smul]
        congr 1
        dsimp [t]
        exact div_mul_cancel₀ b (ne_of_gt hcpos)
      rw [constr_monomials_apply]
      have hgoal := pos_functional_cauchyPower_nonneg u hu1 hupos ht0 ht1 p
      convert hgoal using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      unfold powCoeff
      rw [hsmul]
