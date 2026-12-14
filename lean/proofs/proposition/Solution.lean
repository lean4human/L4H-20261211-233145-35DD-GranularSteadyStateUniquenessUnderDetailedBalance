import Target

open scoped BigOperators

private def Granular.cells (C : ℕ) : Finset ℕ := Finset.Icc 3 C

private def Granular.channels (C : ℕ) : Finset (ℕ × ℕ) :=
  ((Granular.cells C).product (Granular.cells C)).filter
    (fun a => a.1 ≤ a.2 ∧ a.1 + a.2 - 2 ≤ C)

private def Granular.productOrder (a : ℕ × ℕ) : ℕ := a.1 + a.2 - 2

private def Granular.delta (i j : ℕ) : ℝ := if i = j then 1 else 0

private def Granular.gainPair (k i : ℕ) : ℕ × ℕ := (i, k - i + 2)

private def Granular.lossPair (k l : ℕ) : ℕ × ℕ :=
  (min k (l - k + 2), max k (l - k + 2))

private theorem Granular.mem_channels {C : ℕ} {a : ℕ × ℕ} :
    a ∈ Granular.channels C ↔
      3 ≤ a.1 ∧ a.1 ≤ a.2 ∧ 3 ≤ a.2 ∧ Granular.productOrder a ≤ C := by
  constructor
  · intro ha
    obtain ⟨hab, hab'⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
    exact ⟨(Finset.mem_Icc.mp h1).1, hab'.1, (Finset.mem_Icc.mp h2).1, hab'.2⟩
  · intro ha
    rcases ha with ⟨h1, h12, h2, hC⟩
    have hC' : a.1 + a.2 - 2 ≤ C := hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, Finset.mem_Icc.mpr ⟨h2, by omega⟩⟩,
      h12, hC'⟩

private theorem Granular.channel_mem_cells {C : ℕ} {a : ℕ × ℕ}
    (ha : a ∈ Granular.channels C) :
    a.1 ∈ Granular.cells C ∧ a.2 ∈ Granular.cells C ∧
      Granular.productOrder a ∈ Granular.cells C := by
  have ⟨h1, h12, h2, hC⟩ := Granular.mem_channels.mp ha
  simp only [Granular.cells, Finset.mem_Icc, Granular.productOrder] at hC ⊢
  omega

private theorem Granular.gain_split (k : ℕ) (F : ℕ → ℕ → ℝ)
    (hsym : ∀ i j, F i j = F j i) :
    (1 / 2 : ℝ) * (∑ i ∈ Finset.Icc 3 (k - 1),
      F i (k - i + 2) * (1 + Granular.delta i (k - i + 2))) =
      ∑ i ∈ (Finset.Icc 3 (k - 1)).filter (fun i => i ≤ k - i + 2),
        F i (k - i + 2) := by
  let B := Finset.Icc 3 (k - 1)
  let e (i : ℕ) := k - i + 2
  let f (i : ℕ) := if i ≤ e i then F i (e i) else 0
  have heB (i : ℕ) (hi : i ∈ B) : e i ∈ B := by
    simp only [B, e, Finset.mem_Icc] at hi ⊢
    omega
  have hee (i : ℕ) (hi : i ∈ B) : e (e i) = i := by
    simp only [B, e, Finset.mem_Icc] at hi ⊢
    omega
  have hsum : ∑ i ∈ B, f (e i) = ∑ i ∈ B, f i := by
    refine Finset.sum_bij' (fun i _ => e i) (fun i _ => e i)
      heB heB (fun i hi => hee i hi) (fun i hi => hee i hi) (fun _ _ => rfl)
  have hp (i : ℕ) (hi : i ∈ B) :
      F i (e i) * (1 + Granular.delta i (e i)) = f i + f (e i) := by
    dsimp [f]
    rw [hee i hi, hsym (e i) i]
    rcases lt_trichotomy i (e i) with h | h | h
    · simp [Granular.delta, h.le, h.ne, not_le.mpr h]
    · rw [ite_eq_left h.le, ite_eq_left h.ge, Granular.delta, ite_eq_left h]
      ring
    · simp [Granular.delta, h.le, h.ne', not_le.mpr h]
  change (1 / 2 : ℝ) * (∑ i ∈ B, F i (e i) * (1 + Granular.delta i (e i))) =
    ∑ i ∈ B.filter (fun i => i ≤ e i), F i (e i)
  rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, hsum, Finset.sum_filter]
  change (1 / 2 : ℝ) * ((∑ i ∈ B, f i) + (∑ i ∈ B, f i)) = ∑ i ∈ B, f i
  ring

private theorem Granular.gain_eq (C k : ℕ) (hk : k ∈ Granular.cells C)
    (F : ℕ → ℕ → ℝ) (hsym : ∀ i j, F i j = F j i) :
    (1 / 2 : ℝ) * (∑ i ∈ Finset.Icc 3 (k - 1),
      F i (k - i + 2) * (1 + Granular.delta i (k - i + 2))) =
      ∑ a ∈ Granular.channels C, if k = Granular.productOrder a then F a.1 a.2 else 0 := by
  rw [Granular.gain_split k F hsym, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ => Granular.gainPair k i) (fun a _ => a.1)
    ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi, hle⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
    have hk := (Finset.mem_Icc.mp hk).2
    refine Finset.mem_filter.mpr ⟨Granular.mem_channels.mpr ?_, ?_⟩ <;>
      dsimp [Granular.gainPair, Granular.productOrder] <;> omega
  · intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, h12, h2, hC⟩ := Granular.mem_channels.mp ha
    change k = a.1 + a.2 - 2 at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, by omega⟩
  · intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, _, h2, _⟩ := Granular.mem_channels.mp ha
    change k = a.1 + a.2 - 2 at he
    apply Prod.ext
    · rfl
    · change k - a.1 + 2 = a.2
      omega

private theorem Granular.loss_eq (C k : ℕ) (hk : k ∈ Granular.cells C)
    (F : ℕ → ℕ → ℝ) (hsym : ∀ i j, F i j = F j i) :
    (∑ l ∈ Finset.Icc (k + 1) C,
      F k (l - k + 2) * (1 + Granular.delta l (2 * k - 2))) =
      ∑ a ∈ Granular.channels C,
        ((if k = a.1 then F a.1 a.2 else 0) + (if k = a.2 then F a.1 a.2 else 0)) := by
  have hweight (a : ℕ × ℕ) :
      ((if k = a.1 then F a.1 a.2 else 0) + (if k = a.2 then F a.1 a.2 else 0)) =
        if k = a.1 ∨ k = a.2 then F a.1 a.2 * (1 + Granular.delta a.1 a.2) else 0 := by
    by_cases h1 : k = a.1 <;> by_cases h2 : k = a.2
    · have h : a.1 = a.2 := h1.symm.trans h2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Or.inl h1), Granular.delta, ite_eq_left h]
      ring
    · have h : a.1 ≠ a.2 := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1), Granular.delta, ite_eq_right h]
      ring
    · have h : a.1 ≠ a.2 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2), Granular.delta, ite_eq_right h]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩), add_zero]
  simp_rw [hweight, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun l _ => Granular.lossPair k l)
    (fun a _ => Granular.productOrder a) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    have hk := (Finset.mem_Icc.mp hk).1
    obtain ⟨hl, hlC⟩ := Finset.mem_Icc.mp hl
    refine Finset.mem_filter.mpr ⟨Granular.mem_channels.mpr ?_, ?_⟩ <;>
      dsimp [Granular.lossPair, Granular.productOrder] <;> omega
  · intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, _, h2, hC⟩ := Granular.mem_channels.mp ha
    refine Finset.mem_Icc.mpr ⟨?_, hC⟩
    dsimp [Granular.productOrder]
    omega
  · intro l hl
    simp only [Granular.lossPair, Granular.productOrder, Finset.mem_Icc] at hl ⊢
    omega
  · intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, h12, h2, _⟩ := Granular.mem_channels.mp ha
    rcases he with h | h <;> apply Prod.ext <;>
      dsimp [Granular.lossPair, Granular.productOrder] <;> omega
  · intro l hl
    have hk := Finset.mem_Icc.mp hk
    have hl := Finset.mem_Icc.mp hl
    dsimp [Granular.lossPair]
    rcases le_total k (l - k + 2) with h | h
    · rw [min_eq_left h, max_eq_right h]
      have he : l = 2 * k - 2 ↔ k = l - k + 2 := by omega
      simp [Granular.delta, he]
    · rw [min_eq_right h, max_eq_left h, hsym (l - k + 2) k]
      have he : l = 2 * k - 2 ↔ l - k + 2 = k := by omega
      simp [Granular.delta, he]

private noncomputable def Granular.reaction (C k : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i ∈ Finset.Icc 3 (k - 1),
      F i (k - i + 2) * (1 + Granular.delta i (k - i + 2))) -
    (∑ l ∈ Finset.Icc (k + 1) C,
      F k (l - k + 2) * (1 + Granular.delta l (2 * k - 2)))

private theorem Granular.reaction_weighted (C : ℕ) (F : ℕ → ℕ → ℝ)
    (hsym : ∀ i j, F i j = F j i) (w : ℕ → ℝ) :
    (∑ k ∈ Granular.cells C, w k * Granular.reaction C k F) =
      ∑ a ∈ Granular.channels C,
        F a.1 a.2 * (w (Granular.productOrder a) - w a.1 - w a.2) := by
  classical
  let term (k : ℕ) (a : ℕ × ℕ) :=
    (if k = Granular.productOrder a then F a.1 a.2 else 0) -
      ((if k = a.1 then F a.1 a.2 else 0) + (if k = a.2 then F a.1 a.2 else 0))
  calc
    _ = ∑ k ∈ Granular.cells C, ∑ a ∈ Granular.channels C, w k * term k a := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Granular.reaction, Granular.gain_eq C k hk F hsym, Granular.loss_eq C k hk F hsym,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ a ∈ Granular.channels C, ∑ k ∈ Granular.cells C, w k * term k a :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨hi, hj, hp⟩ := Granular.channel_mem_cells ha
      have hselect (i : ℕ) (hi : i ∈ Granular.cells C) :
          (∑ k ∈ Granular.cells C, w k * (if k = i then F a.1 a.2 else 0)) =
            w i * F a.1 a.2 := by
        rw [Finset.sum_eq_single_of_mem i hi]
        · simp
        · intro k _ hki
          simp [hki]
      simp only [term, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hselect _ hp, hselect _ hi, hselect _ hj]
      ring

private noncomputable def Granular.flux (p q : ℕ → ℕ → ℝ) (Q : ℕ → ℝ) (i j : ℕ) : ℝ :=
  p (min i j) (max i j) * Q i * Q j -
    q (min i j) (max i j) * Q (i + j - 2)

private theorem Granular.flux_symm (p q : ℕ → ℕ → ℝ) (Q : ℕ → ℝ) (i j : ℕ) :
    Granular.flux p q Q i j = Granular.flux p q Q j i := by
  unfold Granular.flux
  rw [min_comm j i, max_comm j i, Nat.add_comm j i]
  ring

private theorem Granular.sum_flux_zero (C : ℕ) (hC : 3 ≤ C)
    (p q : ℕ → ℕ → ℝ) (Q : ℕ → ℝ) (hQ : ∀ k ∈ Granular.cells C, 0 < Q k)
    (hs : ∀ k ∈ Granular.cells C,
      Granular.reaction C k (Granular.flux p q Q) +
        Q k * (∑ a ∈ Granular.channels C, Granular.flux p q Q a.1 a.2) = 0) :
    (∑ a ∈ Granular.channels C, Granular.flux p q Q a.1 a.2) = 0 := by
  let w (k : ℕ) := (k : ℝ) - 2
  let F := Granular.flux p q Q
  let S := ∑ a ∈ Granular.channels C, F a.1 a.2
  have hw (a : ℕ × ℕ) (ha : a ∈ Granular.channels C) :
      w (Granular.productOrder a) - w a.1 - w a.2 = 0 := by
    obtain ⟨h1, _, _, _⟩ := Granular.mem_channels.mp ha
    simp only [w, Granular.productOrder, Nat.cast_sub (by omega : 2 ≤ a.1 + a.2),
      Nat.cast_add, Nat.cast_ofNat]
    ring
  have hreaction : (∑ k ∈ Granular.cells C, w k * Granular.reaction C k F) = 0 := by
    rw [Granular.reaction_weighted C F (Granular.flux_symm p q Q) w]
    exact Finset.sum_eq_zero fun a ha => by rw [hw a ha, mul_zero]
  have hweighted : (∑ k ∈ Granular.cells C, w k * (Granular.reaction C k F + Q k * S)) = 0 :=
    Finset.sum_eq_zero fun k hk =>
      (congrArg (fun z : ℝ => w k * z) (hs k hk)).trans (mul_zero _)
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, hreaction,
    zero_add] at hweighted
  have hpositive : 0 < ∑ k ∈ Granular.cells C, w k * Q k := by
    have h3 : 3 ∈ Granular.cells C := Finset.mem_Icc.mpr ⟨le_rfl, hC⟩
    refine Finset.sum_pos' (fun k hk => mul_nonneg ?_ (hQ k hk).le) ⟨3, h3, ?_⟩
    · have hk : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp [w]
      exact sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ k by omega))
    · exact mul_pos (by norm_num [w]) (hQ 3 h3)
  exact (mul_eq_zero.mp hweighted).resolve_left hpositive.ne'

private theorem Granular.entropy_term (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x - y) * (Real.log y - Real.log x) ≤ 0 ∧
    ((x - y) * (Real.log y - Real.log x) = 0 → x = y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (sub_pos.mpr ((Real.log_lt_log_iff hx hy).mpr h))
    exact ⟨hneg.le, fun hz => False.elim (hneg.ne hz)⟩
  · simp
  · have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr h)
      (sub_neg.mpr ((Real.log_lt_log_iff hy hx).mpr h))
    exact ⟨hneg.le, fun hz => False.elim (hneg.ne hz)⟩

private theorem Granular.balanced_ratio (C : ℕ)
    (p q : ℕ → ℕ → ℝ) (D Q : ℕ → ℝ)
    (hp : ∀ a ∈ Granular.channels C, 0 < p a.1 a.2)
    (hD : ∀ k ∈ Granular.cells C, 0 < D k)
    (hQ : ∀ k ∈ Granular.cells C, 0 < Q k)
    (hDb : ∀ a ∈ Granular.channels C, Granular.flux p q D a.1 a.2 = 0)
    (hQr : ∀ k ∈ Granular.cells C, Granular.reaction C k (Granular.flux p q Q) = 0) :
    ∀ a ∈ Granular.channels C,
      (Q a.1 / D a.1) * (Q a.2 / D a.2) =
        Q (Granular.productOrder a) / D (Granular.productOrder a) := by
  let R (k : ℕ) := Q k / D k
  let w (k : ℕ) := Real.log (R k)
  let F := Granular.flux p q Q
  let contribution (a : ℕ × ℕ) :=
    F a.1 a.2 * (w (Granular.productOrder a) - w a.1 - w a.2)
  have hR (k : ℕ) (hk : k ∈ Granular.cells C) : 0 < R k :=
    div_pos (hQ k hk) (hD k hk)
  have hQR (k : ℕ) (hk : k ∈ Granular.cells C) : R k * D k = Q k :=
    div_mul_cancel₀ _ (hD k hk).ne'
  have hrow : (∑ k ∈ Granular.cells C, w k * Granular.reaction C k F) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hQr k hk, mul_zero]
  rw [Granular.reaction_weighted C F (Granular.flux_symm p q Q) w] at hrow
  have hsum : ∑ a ∈ Granular.channels C, contribution a = 0 := hrow
  have hlocal (a : ℕ × ℕ) (ha : a ∈ Granular.channels C) :
      contribution a ≤ 0 ∧
      (contribution a = 0 → R a.1 * R a.2 = R (Granular.productOrder a)) := by
    obtain ⟨hi, hj, hs⟩ := Granular.channel_mem_cells ha
    have hij := (Granular.mem_channels.mp ha).2.1
    let l := Granular.productOrder a
    let K := p a.1 a.2 * D a.1 * D a.2
    let x := R a.1 * R a.2
    let y := R l
    have hK : 0 < K := mul_pos (mul_pos (hp a ha) (hD a.1 hi)) (hD a.2 hj)
    have hDb' : K = q a.1 a.2 * D l := by
      have h := hDb a ha
      rw [Granular.flux, min_eq_left hij, max_eq_right hij] at h
      exact sub_eq_zero.mp h
    have hF : F a.1 a.2 = K * (x - y) := by
      change Granular.flux p q Q a.1 a.2 = _
      rw [Granular.flux, min_eq_left hij, max_eq_right hij]
      change p a.1 a.2 * Q a.1 * Q a.2 - q a.1 a.2 * Q l = _
      rw [← hQR a.1 hi, ← hQR a.2 hj, ← hQR l hs]
      calc
        _ = K * x - (q a.1 a.2 * D l) * y := by dsimp [K, x, y]; ring
        _ = _ := by rw [← hDb']; ring
    have hw : w l - w a.1 - w a.2 = Real.log y - Real.log x := by
      change Real.log (R l) - Real.log (R a.1) - Real.log (R a.2) =
        Real.log (R l) - Real.log (R a.1 * R a.2)
      rw [Real.log_mul (hR a.1 hi).ne' (hR a.2 hj).ne']
      ring
    have hterm : contribution a = K * ((x - y) * (Real.log y - Real.log x)) := by
      change F a.1 a.2 * (w l - w a.1 - w a.2) = _
      rw [hF, hw, mul_assoc]
    have h := Granular.entropy_term x y (mul_pos (hR a.1 hi) (hR a.2 hj)) (hR l hs)
    rw [hterm]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hK.le h.1,
      fun hz => h.2 ((mul_eq_zero.mp hz).resolve_left hK.ne')⟩
  intro a ha
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun b hb => (hlocal b hb).1)).mp hsum
  exact (hlocal a ha).2 (hz a ha)

private theorem Granular.ratio_eq_power (C : ℕ) (R : ℕ → ℝ)
    (hR : ∀ a ∈ Granular.channels C,
      R a.1 * R a.2 = R (Granular.productOrder a)) :
    ∀ k ∈ Granular.cells C, R k = R 3 ^ (k - 2) := by
  have hn (n : ℕ) : n + 3 ≤ C → R (n + 3) = R 3 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hC
      have ha : (3, n + 3) ∈ Granular.channels C := by
        apply Granular.mem_channels.mpr
        dsimp [Granular.productOrder]
        omega
      have hstep := hR (3, n + 3) ha
      change R 3 * R (n + 3) = R (3 + (n + 3) - 2) at hstep
      rw [show 3 + (n + 3) - 2 = n + 1 + 3 by omega, ih (by omega)] at hstep
      simpa only [pow_succ', Nat.succ_eq_add_one] using hstep.symm
  intro k hk
  obtain ⟨hk3, hkC⟩ := Finset.mem_Icc.mp hk
  simpa only [Nat.sub_add_cancel hk3, show k - 3 + 1 = k - 2 by omega]
    using hn (k - 3) (by omega)

private theorem Granular.ratio_eq_one (C : ℕ) (hC : 3 ≤ C) (D Q : ℕ → ℝ)
    (hD : ∀ k ∈ Granular.cells C, 0 < D k)
    (hQ : ∀ k ∈ Granular.cells C, 0 < Q k)
    (hDs : (∑ k ∈ Granular.cells C, D k) = 1)
    (hQs : (∑ k ∈ Granular.cells C, Q k) = 1)
    (hpow : ∀ k ∈ Granular.cells C, Q k / D k = (Q 3 / D 3) ^ (k - 2)) :
    ∀ k ∈ Granular.cells C, Q k = D k := by
  have h3 : 3 ∈ Granular.cells C := Finset.mem_Icc.mpr ⟨le_rfl, hC⟩
  have hpos := div_pos (hQ 3 h3) (hD 3 h3)
  have heq : Q 3 / D 3 = 1 := by
    rcases lt_trichotomy (Q 3 / D 3) 1 with h | h | h
    · have hh (k : ℕ) (hk : k ∈ Granular.cells C) : Q k < D k := by
        have hk' : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have hh : Q k / D k < 1 := by
          rw [hpow k hk]
          exact pow_lt_one₀ hpos.le h (by omega)
        have hh' := (div_lt_iff₀ (hD k hk)).mp hh
        simpa only [one_mul] using hh'
      have hs := Finset.sum_lt_sum_of_nonempty ⟨3, h3⟩ hh
      rw [hQs, hDs] at hs
      exact (lt_irrefl _ hs).elim
    · exact h
    · have hh (k : ℕ) (hk : k ∈ Granular.cells C) : D k < Q k := by
        have hk' : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have hh : 1 < Q k / D k := by
          rw [hpow k hk]
          exact one_lt_pow₀ h (by omega)
        have hh' := (lt_div_iff₀ (hD k hk)).mp hh
        simpa only [one_mul] using hh'
      have hs := Finset.sum_lt_sum_of_nonempty ⟨3, h3⟩ hh
      rw [hQs, hDs] at hs
      exact (lt_irrefl _ hs).elim
  intro k hk
  have hh := hpow k hk
  rw [heq, one_pow] at hh
  simpa only [one_mul] using (div_eq_iff (hD k hk).ne').mp hh

private def Granular.physical (C : ℕ) (Q : ℕ → ℝ) : Prop :=
  (∀ k, 3 ≤ k → k ≤ C → 0 < Q k) ∧ (∑ k ∈ Granular.cells C, Q k) = 1

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ (C : ℕ), 3 ≤ C → ∀ p q : ℕ → ℕ → ℝ,
    (∀ a ∈ Granular.channels C, 0 < p a.1 a.2 ∧ 0 < q a.1 a.2) →
    ∀ D : ℕ → ℝ, Granular.physical C D →
      (∀ a ∈ Granular.channels C, Granular.flux p q D a.1 a.2 = 0) →
      ∀ Q : ℕ → ℝ, Granular.physical C Q →
        (∀ k, 3 ≤ k → k ≤ C →
          Granular.reaction C k (Granular.flux p q Q) +
            Q k * (∑ a ∈ Granular.channels C, Granular.flux p q Q a.1 a.2) = 0) →
        ∀ k, 3 ≤ k → k ≤ C → Q k = D k
  intro C hC p q hpq D hD hDb Q hQ hQs
  have hDp (k : ℕ) (hk : k ∈ Granular.cells C) : 0 < D k :=
    hD.1 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hQp (k : ℕ) (hk : k ∈ Granular.cells C) : 0 < Q k :=
    hQ.1 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hs (k : ℕ) (hk : k ∈ Granular.cells C) :
      Granular.reaction C k (Granular.flux p q Q) +
        Q k * (∑ a ∈ Granular.channels C, Granular.flux p q Q a.1 a.2) = 0 :=
    hQs k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have htotal := Granular.sum_flux_zero C hC p q Q hQp hs
  have hr (k : ℕ) (hk : k ∈ Granular.cells C) :
      Granular.reaction C k (Granular.flux p q Q) = 0 := by
    simpa only [htotal, mul_zero, add_zero] using hs k hk
  have hratio := Granular.balanced_ratio C p q D Q
    (fun a ha => (hpq a ha).1) hDp hQp hDb hr
  have hpow := Granular.ratio_eq_power C (fun k => Q k / D k) hratio
  intro k hk3 hkC
  exact Granular.ratio_eq_one C hC D Q hDp hQp hD.2 hQ.2 hpow k
    (Finset.mem_Icc.mpr ⟨hk3, hkC⟩)
