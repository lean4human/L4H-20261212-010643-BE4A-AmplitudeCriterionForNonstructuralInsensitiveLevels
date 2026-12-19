import Target

private lemma be4a_sigma_sum {m : ℕ} (σ : Fin m → Fin m) (hσ : ∀ z, σ (σ z) = z)
    (S : Finset (Fin m)) (hS : ∀ z ∈ S, σ z ∈ S) (g : Fin m → ℝ) :
    S.sum (fun z => g (σ z)) = S.sum g := by
  refine Finset.sum_bij (fun z _ => σ z) (fun z hz => hS z hz) ?_ ?_ (fun _ _ => rfl)
  · intro z1 _ z2 _ h
    have := congrArg σ h
    rwa [hσ z1, hσ z2] at this
  · intro z hz
    exact ⟨σ z, hS z hz, hσ z⟩

private lemma be4a_ratio {m : ℕ} {σ : Fin m → Fin m} {κ : Fin m → ℝ} {K r : ℝ}
    (hκpos : ∀ z, 0 < κ z) (hκK : ∀ z, κ z * κ (σ z) = K)
    (hrpos : 0 < r) (hr2 : r * r = K) (z : Fin m) :
    κ (σ z) / r = r / κ z := by
  rw [div_eq_div_iff (ne_of_gt hrpos) (ne_of_gt (hκpos z)), mul_comm, hκK z, hr2]

private lemma be4a_Pσ {m N : ℕ} {σ : Fin m → Fin m} {κ : Fin m → ℝ} {K r : ℝ}
    {A : Fin N → Fin m → ℝ}
    (hσ : ∀ z, σ (σ z) = z) (hκpos : ∀ z, 0 < κ z) (hκK : ∀ z, κ z * κ (σ z) = K)
    (hrpos : 0 < r) (hr2 : r * r = K) (ν : Fin N) (z : Fin m) :
    A ν (σ z) + κ (σ z) * A ν (σ (σ z)) / r =
      (r / κ z) * (A ν z + κ z * A ν (σ z) / r) := by
  have h1 : κ (σ z) / r = r / κ z := be4a_ratio hκpos hκK hrpos hr2 z
  have hκne : κ z ≠ 0 := ne_of_gt (hκpos z)
  have hrne : r ≠ 0 := ne_of_gt hrpos
  rw [hσ z]
  have h2 : (r / κ z) * (κ z * A ν (σ z) / r) = A ν (σ z) := by
    field_simp [hκne, hrne]
  have h3 : κ (σ z) * A ν z / r = (r / κ z) * A ν z := by
    rw [mul_div_right_comm, h1]
  rw [mul_add, h2, h3, add_comm]

private lemma be4a_Mσ {m N : ℕ} {σ : Fin m → Fin m} {κ : Fin m → ℝ} {K r : ℝ}
    {A : Fin N → Fin m → ℝ}
    (hσ : ∀ z, σ (σ z) = z) (hκpos : ∀ z, 0 < κ z) (hκK : ∀ z, κ z * κ (σ z) = K)
    (hrpos : 0 < r) (hr2 : r * r = K) (ν : Fin N) (z : Fin m) :
    A ν (σ z) - κ (σ z) * A ν (σ (σ z)) / r =
      -(r / κ z) * (A ν z - κ z * A ν (σ z) / r) := by
  have h1 : κ (σ z) / r = r / κ z := be4a_ratio hκpos hκK hrpos hr2 z
  have hκne : κ z ≠ 0 := ne_of_gt (hκpos z)
  have hrne : r ≠ 0 := ne_of_gt hrpos
  rw [hσ z]
  have h2 : (r / κ z) * (κ z * A ν (σ z) / r) = A ν (σ z) := by
    field_simp [hκne, hrne]
  have h3 : κ (σ z) * A ν z / r = (r / κ z) * A ν z := by
    rw [mul_div_right_comm, h1]
  rw [neg_mul, mul_sub, h2, h3, neg_sub]

private lemma be4a_comb (a b r c : ℝ) (hrne : r ≠ 0) :
    (1 - c) * a - c * b =
      ((1 - c * (1 + r)) / 2) * (a + b / r) + ((1 + c * (r - 1)) / 2) * (a - b / r) := by
  field_simp [hrne]
  ring

private lemma be4a_dir1 {m N : ℕ} (σ : Fin m → Fin m) (κ : Fin m → ℝ) (K r : ℝ)
    (A : Fin N → Fin m → ℝ)
    (hσ : ∀ z, σ (σ z) = z) (hκpos : ∀ z, 0 < κ z) (hκK : ∀ z, κ z * κ (σ z) = K)
    (hrpos : 0 < r) (hr2 : r * r = K)
    (π : Fin m → ℝ) (c : ℝ) (hπ0 : ∀ z, 0 ≤ π z) (hπ1 : Finset.univ.sum π = 1)
    (hcne : c ≠ 1 / (1 + r))
    (hzero : ∀ ν : Fin N,
      Finset.univ.sum (fun z => π z * ((1 - c) * A ν z - c * (κ z * A ν (σ z)))) = 0) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ (∀ z ∈ S, σ z ∈ S) ∧
      ∃ a b : Fin m → ℝ, (∀ z ∈ S, 1 ≤ a z) ∧
        ∀ ν : Fin N,
          S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r)) =
            S.sum (fun z => b z * (A ν z - κ z * A ν (σ z) / r)) := by
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have h1rpos : 0 < 1 + r := by linarith
  let α : ℝ := (1 - c * (1 + r)) / 2
  let β : ℝ := (1 + c * (r - 1)) / 2
  have hαne : α ≠ 0 := by
    intro hα
    apply hcne
    have h2 : c * (1 + r) = 1 := by dsimp only [α] at hα; linarith
    exact eq_div_of_mul_eq (ne_of_gt h1rpos) h2
  let lam : ℝ := -β / α
  have hPM : ∀ ν : Fin N,
      Finset.univ.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) =
        Finset.univ.sum (fun z => (lam * π z) * (A ν z - κ z * A ν (σ z) / r)) := by
    intro ν
    have hz := hzero ν
    have hexp : Finset.univ.sum (fun z => π z * ((1 - c) * A ν z - c * (κ z * A ν (σ z)))) =
        α * Finset.univ.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) +
        β * Finset.univ.sum (fun z => π z * (A ν z - κ z * A ν (σ z) / r)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [be4a_comb (A ν z) (κ z * A ν (σ z)) r c hrne]
      dsimp only [α, β]; ring
    rw [hexp] at hz
    have hsol : Finset.univ.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) =
        lam * Finset.univ.sum (fun z => π z * (A ν z - κ z * A ν (σ z) / r)) := by
      have h1 : α * Finset.univ.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) =
          (-β) * Finset.univ.sum (fun z => π z * (A ν z - κ z * A ν (σ z) / r)) := by linarith
      dsimp only [lam]
      rw [div_mul_eq_mul_div, eq_div_iff hαne, mul_comm, h1]
    rw [hsol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun z => 0 < π z ∨ 0 < π (σ z))
  have hSinv : ∀ z ∈ S, σ z ∈ S := by
    intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [hσ z]; exact hz.symm
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hπall : ∀ z, π z = 0 := by
      intro z
      have hnot : z ∉ S := by rw [hempty]; exact Finset.notMem_empty z
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnot
      exact le_antisymm hnot.1 (hπ0 z)
    have : Finset.univ.sum π = 0 := Finset.sum_eq_zero fun z _ => hπall z
    linarith
  let w : Fin m → ℝ := fun z => π z + π (σ z) * (r / κ z)
  have hwpos : ∀ z ∈ S, 0 < w z := by
    intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hrκ : 0 < r / κ z := div_pos hrpos (hκpos z)
    dsimp only [w]
    rcases hz with h1 | h2
    · linarith [mul_nonneg (hπ0 (σ z)) (le_of_lt hrκ)]
    · linarith [hπ0 z, mul_pos h2 hrκ]
  let C : ℝ := 1 + S.sum (fun z => (w z)⁻¹)
  have hCw : ∀ z ∈ S, 1 ≤ C * w z := by
    intro z hz
    have hwz : 0 < w z := hwpos z hz
    have hle : (w z)⁻¹ ≤ S.sum (fun y => (w y)⁻¹) :=
      Finset.single_le_sum (fun y hy => inv_nonneg.mpr (le_of_lt (hwpos y hy))) hz
    have h1 : (w z)⁻¹ ≤ C := by dsimp only [C]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hwz)
    rwa [inv_mul_cancel₀ (ne_of_gt hwz)] at h2
  refine ⟨S, hSne, hSinv, fun z => C * w z, fun z => 2 * C * lam * π z, hCw, ?_⟩
  intro ν
  have hπzero : ∀ z, z ∉ S → π z = 0 := by
    intro z hnot
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnot
    exact le_antisymm hnot.1 (hπ0 z)
  have hPsum : S.sum (fun z => w z * (A ν z + κ z * A ν (σ z) / r)) =
      2 * Finset.univ.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) := by
    have h1 : S.sum (fun z => w z * (A ν z + κ z * A ν (σ z) / r)) =
        S.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) +
        S.sum (fun z => π (σ z) * (A ν (σ z) + κ (σ z) * A ν (σ (σ z)) / r)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [w]
      rw [be4a_Pσ hσ hκpos hκK hrpos hr2 ν z]; ring
    rw [h1, be4a_sigma_sum σ hσ S hSinv (fun z => π z * (A ν z + κ z * A ν (σ z) / r))]
    have h2 : S.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) =
        Finset.univ.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) := by
      refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz => ?_
      rw [hπzero z hz, zero_mul]
    rw [h2]; ring
  have hMsum : S.sum (fun z => (2 * C * lam * π z) * (A ν z - κ z * A ν (σ z) / r)) =
      2 * C * Finset.univ.sum (fun z => (lam * π z) * (A ν z - κ z * A ν (σ z) / r)) := by
    have h1 : S.sum (fun z => (2 * C * lam * π z) * (A ν z - κ z * A ν (σ z) / r)) =
        2 * C * S.sum (fun z => (lam * π z) * (A ν z - κ z * A ν (σ z) / r)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1]; congr 1
    refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz => ?_
    rw [hπzero z hz, mul_zero, zero_mul]
  calc S.sum (fun z => C * w z * (A ν z + κ z * A ν (σ z) / r))
      = C * S.sum (fun z => w z * (A ν z + κ z * A ν (σ z) / r)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    _ = 2 * C * Finset.univ.sum (fun z => π z * (A ν z + κ z * A ν (σ z) / r)) := by
          rw [hPsum]; ring
    _ = 2 * C * Finset.univ.sum (fun z => (lam * π z) * (A ν z - κ z * A ν (σ z) / r)) := by
          rw [hPM ν]
    _ = S.sum (fun z => (2 * C * lam * π z) * (A ν z - κ z * A ν (σ z) / r)) := hMsum.symm

private lemma be4a_dir2 {m N : ℕ} (σ : Fin m → Fin m) (κ : Fin m → ℝ) (K r : ℝ)
    (A : Fin N → Fin m → ℝ)
    (hσ : ∀ z, σ (σ z) = z) (hκpos : ∀ z, 0 < κ z) (hκK : ∀ z, κ z * κ (σ z) = K)
    (hKpos : 0 < K) (hrpos : 0 < r) (hr2 : r * r = K)
    (S : Finset (Fin m)) (hSne : S.Nonempty) (hSinv : ∀ z ∈ S, σ z ∈ S)
    (a b : Fin m → ℝ) (ha1 : ∀ z ∈ S, 1 ≤ a z)
    (heq : ∀ ν : Fin N,
      S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r)) =
        S.sum (fun z => b z * (A ν z - κ z * A ν (σ z) / r))) :
    ∃ (π : Fin m → ℝ) (c : ℝ),
      (∀ z, 0 ≤ π z) ∧ Finset.univ.sum π = 1 ∧ c ≠ 1 / (1 + r) ∧
      ∀ ν : Fin N,
        Finset.univ.sum (fun z => π z * ((1 - c) * A ν z - c * (κ z * A ν (σ z)))) = 0 := by
  have hrne : r ≠ 0 := ne_of_gt hrpos
  let Aeff : Fin m → ℝ := fun z => a z + a (σ z) * (r / κ z)
  let Beff : Fin m → ℝ := fun z => b z - b (σ z) * (r / κ z)
  have hApos : ∀ z ∈ S, 1 ≤ Aeff z := by
    intro z hz
    have h1 : 1 ≤ a z := ha1 z hz
    have h2 : 0 ≤ a (σ z) := by linarith [ha1 (σ z) (hSinv z hz)]
    have h3 : 0 ≤ r / κ z := le_of_lt (div_pos hrpos (hκpos z))
    dsimp only [Aeff]; linarith [mul_nonneg h2 h3]
  have h1rpos : 0 < 1 + r := by linarith
  let D : ℝ := 2 + |r - 1| / (1 + r) + S.sum (fun z => |Beff z|)
  have hDpos : 0 < D := by
    have h1 : 0 ≤ |r - 1| / (1 + r) := div_nonneg (abs_nonneg _) (le_of_lt h1rpos)
    have h2 : 0 ≤ S.sum (fun z => |Beff z|) := Finset.sum_nonneg fun z _ => abs_nonneg _
    dsimp only [D]; linarith
  let t : ℝ := D⁻¹
  have htpos : 0 < t := inv_pos.mpr hDpos
  have htB : ∀ z ∈ S, t * |Beff z| ≤ Aeff z := by
    intro z hz
    have h1 : |Beff z| ≤ S.sum (fun y => |Beff y|) :=
      Finset.single_le_sum (fun y _ => abs_nonneg (Beff y)) hz
    have h2 : |Beff z| ≤ D := by
      have : 0 ≤ |r - 1| / (1 + r) := div_nonneg (abs_nonneg _) (le_of_lt h1rpos)
      dsimp only [D]; linarith
    have h3 : t * |Beff z| ≤ 1 := by
      dsimp only [t]; rw [inv_mul_le_iff₀ hDpos]; linarith
    linarith [hApos z hz]
  have hdenom_pos : 0 < 1 + r - t * (r - 1) := by
    have h1 : |r - 1| / (1 + r) < D := by
      have : 0 ≤ S.sum (fun z => |Beff z|) := Finset.sum_nonneg fun z _ => abs_nonneg _
      dsimp only [D]; linarith
    have h2 : t * |r - 1| < 1 + r := by
      dsimp only [t]; rw [inv_mul_lt_iff₀ hDpos]
      have := (div_lt_iff₀ h1rpos).mp h1
      linarith
    have h3 : t * (r - 1) ≤ t * |r - 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt htpos)
    linarith
  classical
  let p : Fin m → ℝ := fun z => if z ∈ S then Aeff z + t * Beff z else 0
  have hp0 : ∀ z, 0 ≤ p z := by
    intro z
    dsimp only [p]
    split_ifs with hz
    · have h1 := htB z hz
      have h2 : -(t * |Beff z|) ≤ t * Beff z := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le (Beff z)) (le_of_lt htpos)
      linarith
    · exact le_refl 0
  have hpsum_pos : 0 < Finset.univ.sum p := by
    rcases hSne with ⟨z0, hz0⟩
    have hσz0 : σ z0 ∈ S := hSinv z0 hz0
    have hprod1 : (r / κ (σ z0)) * (r / κ z0) = 1 := by
      rw [div_mul_div_comm, mul_comm (κ (σ z0)), hκK z0, hr2, div_self (ne_of_gt hKpos)]
    have hAσ : Aeff (σ z0) * (r / κ z0) = Aeff z0 := by
      dsimp only [Aeff]; rw [hσ z0, add_mul, mul_assoc, hprod1, mul_one, add_comm]
    have hBσ : Beff (σ z0) * (r / κ z0) = -Beff z0 := by
      dsimp only [Beff]; rw [hσ z0, sub_mul, mul_assoc, hprod1, mul_one]; ring
    have hcomb_p : p z0 + p (σ z0) * (r / κ z0) = 2 * Aeff z0 := by
      dsimp only [p]; rw [if_pos hz0, if_pos hσz0]
      calc Aeff z0 + t * Beff z0 + (Aeff (σ z0) + t * Beff (σ z0)) * (r / κ z0)
          = Aeff z0 + Aeff (σ z0) * (r / κ z0) +
              t * (Beff z0 + Beff (σ z0) * (r / κ z0)) := by ring
        _ = 2 * Aeff z0 := by rw [hAσ, hBσ]; ring
    have h2A : 0 < 2 * Aeff z0 := by linarith [hApos z0 hz0]
    have hsome : 0 < p z0 ∨ 0 < p (σ z0) := by
      by_contra h
      push_neg at h
      have h1 : p z0 = 0 := le_antisymm h.1 (hp0 z0)
      have h2 : p (σ z0) = 0 := le_antisymm h.2 (hp0 (σ z0))
      rw [h1, h2] at hcomb_p
      linarith
    rcases hsome with h | h
    · exact lt_of_lt_of_le h (Finset.single_le_sum (fun y _ => hp0 y) (Finset.mem_univ z0))
    · exact lt_of_lt_of_le h (Finset.single_le_sum (fun y _ => hp0 y) (Finset.mem_univ (σ z0)))
  let Z : ℝ := Finset.univ.sum p
  let π : Fin m → ℝ := fun z => p z / Z
  let c : ℝ := (1 + t) / (1 + r - t * (r - 1))
  refine ⟨π, c, fun z => div_nonneg (hp0 z) (le_of_lt hpsum_pos), ?_, ?_, ?_⟩
  · dsimp only [π]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hpsum_pos)
  · intro hceq
    dsimp only [c] at hceq
    rw [div_eq_div_iff (ne_of_gt hdenom_pos) (ne_of_gt h1rpos)] at hceq
    have h0 : 2 * r * t = 0 := by linarith
    have hpos2 : 0 < 2 * r * t := mul_pos (mul_pos (by norm_num) hrpos) htpos
    linarith
  · intro ν
    have hpP : Finset.univ.sum (fun z => p z * (A ν z + κ z * A ν (σ z) / r)) =
        2 * S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r)) := by
      have h1 : Finset.univ.sum (fun z => p z * (A ν z + κ z * A ν (σ z) / r)) =
          S.sum (fun z => (Aeff z + t * Beff z) * (A ν z + κ z * A ν (σ z) / r)) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun z hz => by dsimp only [p]; rw [if_pos hz]
        · intro z _ hz; dsimp only [p]; rw [if_neg hz, zero_mul]
      rw [h1]
      have hA : S.sum (fun z => Aeff z * (A ν z + κ z * A ν (σ z) / r)) =
          2 * S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r)) := by
        have : S.sum (fun z => Aeff z * (A ν z + κ z * A ν (σ z) / r)) =
            S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r)) +
            S.sum (fun z => a (σ z) * (A ν (σ z) + κ (σ z) * A ν (σ (σ z)) / r)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only [Aeff]; rw [be4a_Pσ hσ hκpos hκK hrpos hr2 ν z]; ring
        rw [this, be4a_sigma_sum σ hσ S hSinv (fun z => a z * (A ν z + κ z * A ν (σ z) / r))]; ring
      have hB : S.sum (fun z => Beff z * (A ν z + κ z * A ν (σ z) / r)) = 0 := by
        have : S.sum (fun z => Beff z * (A ν z + κ z * A ν (σ z) / r)) =
            S.sum (fun z => b z * (A ν z + κ z * A ν (σ z) / r)) -
            S.sum (fun z => b (σ z) * (A ν (σ z) + κ (σ z) * A ν (σ (σ z)) / r)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only [Beff]; rw [be4a_Pσ hσ hκpos hκK hrpos hr2 ν z]; ring
        rw [this, be4a_sigma_sum σ hσ S hSinv (fun z => b z * (A ν z + κ z * A ν (σ z) / r)),
            sub_self]
      calc S.sum (fun z => (Aeff z + t * Beff z) * (A ν z + κ z * A ν (σ z) / r))
          = S.sum (fun z => Aeff z * (A ν z + κ z * A ν (σ z) / r)) +
            t * S.sum (fun z => Beff z * (A ν z + κ z * A ν (σ z) / r)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => by ring
        _ = 2 * S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r)) := by rw [hA, hB]; ring
    have hpM : Finset.univ.sum (fun z => p z * (A ν z - κ z * A ν (σ z) / r)) =
        2 * t * S.sum (fun z => b z * (A ν z - κ z * A ν (σ z) / r)) := by
      have h1 : Finset.univ.sum (fun z => p z * (A ν z - κ z * A ν (σ z) / r)) =
          S.sum (fun z => (Aeff z + t * Beff z) * (A ν z - κ z * A ν (σ z) / r)) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun z hz => by dsimp only [p]; rw [if_pos hz]
        · intro z _ hz; dsimp only [p]; rw [if_neg hz, zero_mul]
      rw [h1]
      have hA : S.sum (fun z => Aeff z * (A ν z - κ z * A ν (σ z) / r)) = 0 := by
        have : S.sum (fun z => Aeff z * (A ν z - κ z * A ν (σ z) / r)) =
            S.sum (fun z => a z * (A ν z - κ z * A ν (σ z) / r)) -
            S.sum (fun z => a (σ z) * (A ν (σ z) - κ (σ z) * A ν (σ (σ z)) / r)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only [Aeff]; rw [be4a_Mσ hσ hκpos hκK hrpos hr2 ν z]; ring
        rw [this, be4a_sigma_sum σ hσ S hSinv (fun z => a z * (A ν z - κ z * A ν (σ z) / r)),
            sub_self]
      have hB : S.sum (fun z => Beff z * (A ν z - κ z * A ν (σ z) / r)) =
          2 * S.sum (fun z => b z * (A ν z - κ z * A ν (σ z) / r)) := by
        have : S.sum (fun z => Beff z * (A ν z - κ z * A ν (σ z) / r)) =
            S.sum (fun z => b z * (A ν z - κ z * A ν (σ z) / r)) +
            S.sum (fun z => b (σ z) * (A ν (σ z) - κ (σ z) * A ν (σ (σ z)) / r)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only [Beff]; rw [be4a_Mσ hσ hκpos hκK hrpos hr2 ν z]; ring
        rw [this, be4a_sigma_sum σ hσ S hSinv (fun z => b z * (A ν z - κ z * A ν (σ z) / r))]; ring
      calc S.sum (fun z => (Aeff z + t * Beff z) * (A ν z - κ z * A ν (σ z) / r))
          = S.sum (fun z => Aeff z * (A ν z - κ z * A ν (σ z) / r)) +
            t * S.sum (fun z => Beff z * (A ν z - κ z * A ν (σ z) / r)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => by ring
        _ = 2 * t * S.sum (fun z => b z * (A ν z - κ z * A ν (σ z) / r)) := by rw [hA, hB]; ring
    have hcident : (1 - c * (1 + r)) / 2 + t * ((1 + c * (r - 1)) / 2) = 0 := by
      dsimp only [c]
      have hdn : 1 + r - t * (r - 1) ≠ 0 := ne_of_gt hdenom_pos
      field_simp [hdn]
      ring
    have htot : Finset.univ.sum (fun z => p z * ((1 - c) * A ν z - c * (κ z * A ν (σ z)))) = 0 := by
      have hexp : Finset.univ.sum (fun z => p z * ((1 - c) * A ν z - c * (κ z * A ν (σ z)))) =
          ((1 - c * (1 + r)) / 2) * Finset.univ.sum (fun z => p z * (A ν z + κ z * A ν (σ z) / r)) +
          ((1 + c * (r - 1)) / 2) * Finset.univ.sum (fun z => p z * (A ν z - κ z * A ν (σ z) / r)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [be4a_comb (A ν z) (κ z * A ν (σ z)) r c hrne]; ring
      rw [hexp, hpP, hpM, ← heq ν]
      calc ((1 - c * (1 + r)) / 2) * (2 * S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r))) +
            ((1 + c * (r - 1)) / 2) * (2 * t * S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r)))
          = 2 * ((1 - c * (1 + r)) / 2 + t * ((1 + c * (r - 1)) / 2)) *
              S.sum (fun z => a z * (A ν z + κ z * A ν (σ z) / r)) := by ring
        _ = 0 := by rw [hcident]; ring
    have hdiv : Finset.univ.sum (fun z => π z * ((1 - c) * A ν z - c * (κ z * A ν (σ z)))) =
        Finset.univ.sum (fun z => p z * ((1 - c) * A ν z - c * (κ z * A ν (σ z)))) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [π]; ring
    rw [hdiv, htot, zero_div]

theorem wishpool_solution : wishpool_target_prop := by
  intro m N σ κ K A f hm hσ hκpos hκK _hli
  dsimp only
  intro _hpos
  have hKpos : 0 < K := by
    let z0 : Fin m := ⟨0, hm⟩
    have := hκK z0
    rw [← this]
    exact mul_pos (hκpos z0) (hκpos (σ z0))
  have hrpos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  have hr2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (le_of_lt hKpos)
  rw [← not_iff_not]
  push_neg
  constructor
  · rintro ⟨π, c, hπ0, hπ1, hcne, hzero⟩
    exact be4a_dir1 σ κ K (Real.sqrt K) A hσ hκpos hκK hrpos hr2 π c hπ0 hπ1 hcne hzero
  · rintro ⟨S, hSne, hSinv, a, b, ha1, heq⟩
    exact be4a_dir2 σ κ K (Real.sqrt K) A hσ hκpos hκK hKpos hrpos hr2 S hSne hSinv a b ha1 heq
