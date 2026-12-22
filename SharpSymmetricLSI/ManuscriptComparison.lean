module

public import SharpSymmetricLSI.Paper.R7Positive
public import SharpSymmetricLSI.Statements.R04_Prop_2_3
public import SharpSymmetricLSI.Statements.R32_Gaussian_Form

@[expose] public section

/-!
# Symmetric compactness and the bounded comparison in Section 6.3
-/

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SharpLSI

variable {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}

/-- The entropy of the clipped square only involves integrals of bounded continuous
functions of the original observable. -/
private theorem ent_clipped_sq {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {u : α → ℝ} (hu : AEStronglyMeasurable u P)
    {M : ℝ} (hM : 1 ≤ M) :
    ent P (fun x => min |u x| M ^ 2) =
      ENNReal.ofReal (∫ x, psiEnt M hM (u x) ∂P -
        (∫ x, psiSq M (by linarith) (u x) ∂P) *
          Real.log (∫ x, psiSq M (by linarith) (u x) ∂P)) :=
  ent_eq_formula P _ (fun _ => sq_nonneg _)
    (bcf_integrable_comp (psiSq M (by linarith)) hu)
    (bcf_integrable_comp (psiEnt M hM) hu)

set_option maxHeartbeats 1500000 in
/-- Equation (6.17). For each fixed bound on the observable and its energy the
comparison at the Gaussian rate holds uniformly for all sufficiently large N. -/
theorem symmetric_bounded_comparison (hd : 1 ≤ d) (hyp : Hyp V W KV KW)
    (hr : 0 < rStar V W) {μ : ProbabilityMeasure (Torus d)} (hμ : IsMinimizer V W μ)
    {e : ℕ → Torus d → ℝ} {lam : ℕ → ℝ} (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    {C : ℕ → ℕ → ℝ} (hC : IsInverseOfIPlus (Tmat W μ e) C)
    (M E₀ ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ f : Config N d → ℝ,
      MemH1C (gibbs V W N) f → IsSymmetric f →
      (∀ᵐ X ∂gibbs V W N, |f X| ≤ M) → energy V W N f ≤ ENNReal.ofReal E₀ →
      lamG (lamShift lam) C / 2 * ent (gibbs V W N) (fun X => f X ^ 2) ≤
        energy V W N f + ENNReal.ofReal ε := by
  obtain ⟨hγex, hinput⟩ := (((prop_compactness hd hyp hr μ hμ).2 e lam he).2 C hC)
  obtain ⟨γ, hγ⟩ := hγex
  have := hγ.1
  have hG := hinput γ hγ
  obtain ⟨hlpos, hltop, -, -⟩ := gaussian_lsi hd hyp hr hμ he hC hγ
  by_contra hfail
  rw [eventually_atTop] at hfail
  push Not at hfail
  choose Ns hNs f hf using hfail
  have hN : Tendsto Ns atTop atTop := tendsto_atTop_mono hNs tendsto_id
  have hmem : ∀ k, MemH1C (gibbs V W (Ns k)) (f k) := fun k => (hf k).1
  have hP : ∀ k, IsProbabilityMeasure (gibbs V W (Ns k)) :=
    fun k => gibbs_isProbabilityMeasure hyp _
  have hB : ∃ B : ℝ≥0, ∀ k,
      (∫⁻ X, ENNReal.ofReal (f k X ^ 2) ∂gibbs V W (Ns k)) +
        energy V W (Ns k) (f k) ≤ B := by
    refine ⟨(M ^ 2).toNNReal + E₀.toNNReal, fun k => ?_⟩
    rw [ENNReal.coe_add]
    refine add_le_add ?_ (hf k).2.2.2.1
    have := hP k
    calc
      _ ≤ ∫⁻ _X, ENNReal.ofReal (M ^ 2) ∂gibbs V W (Ns k) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(hf k).2.2.1] with X hX
        apply ENNReal.ofReal_le_ofReal
        rw [← sq_abs (f k X)]
        exact pow_le_pow_left₀ (abs_nonneg _) hX 2
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]; rfl
  obtain ⟨φ, _, F, hF, hlaw, -, -, -, -, hcomp⟩ :=
    hG.2.2.1 Ns hN f (fun k => ⟨hmem k, (hf k).2.1⟩) hB
  -- Clipping changes neither the square nor its entropy on the particle spaces.
  let A := max 1 M
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  let χ := fun x : ℝ => min |x| A
  have hχ : LipschitzWith 1 χ := lipschitz_min_abs A
  let H := fun k => ent (gibbs V W (Ns (φ k))) (fun X => f (φ k) X ^ 2)
  let Hlim := ent γ (fun z => (χ ∘ F) z ^ 2)
  have hH : Tendsto H atTop (𝓝 Hlim) := by
    have hsq := hlaw (psiSq A hA0)
    have hlog := (Real.continuous_mul_log.tendsto _).comp hsq
    have ht := ENNReal.tendsto_ofReal ((hlaw (psiEnt A hA)).sub hlog)
    dsimp only [Hlim, χ, Function.comp_apply]
    rw [ent_clipped_sq γ hF.aestronglyMeasurable hA]
    refine ht.congr fun k => ?_
    have := hP (φ k)
    simp only [Function.comp_apply, H]
    rw [← ent_clipped_sq _ (memLp_of_memH1C hyp (hmem (φ k))).aestronglyMeasurable hA]
    refine ent_congr_ae ?_
    filter_upwards [(hf (φ k)).2.2.1] with X hX
    rw [min_eq_left (hX.trans (le_max_right 1 M)), sq_abs]
  have hχF : MemLp (χ ∘ F) 2 γ :=
    MemLp.of_bound (hχ.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable) A
      (Eventually.of_forall fun z => by
        simp only [Function.comp_apply, χ, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_min (abs_nonneg _) hA0)]
        exact min_le_right _ _)
  let l := lamG (lamShift lam) C
  let E := fun k => energy V W (Ns (φ k)) (f (φ k))
  have hrate : l / 2 * (2 / l) = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = (l * l⁻¹) * ((2 : ℝ≥0∞)⁻¹ * 2) := by ac_rfl
      _ = 1 := by rw [ENNReal.mul_inv_cancel hlpos.ne' hltop.ne,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hlim : l / 2 * Hlim ≤ liminf E atTop := by
    calc
      _ ≤ l / 2 * (2 / l * gaussForm (lamShift lam) γ (χ ∘ F)) :=
        mul_le_mul_of_nonneg_left (hG.2.1 _ hχF).1 zero_le
      _ = gaussForm (lamShift lam) γ (χ ∘ F) := by rw [← mul_assoc, hrate, one_mul]
      _ ≤ _ := (hcomp χ ⟨1, hχ⟩).trans (liminf_le_liminf (Eventually.of_forall fun k => by
        simpa only [ENNReal.coe_one, one_pow, one_mul, E] using
          (memH1C_comp_lipschitz hyp (hmem (φ k)) hχ).2))
  -- A fixed positive error survives passage to the lower limit.
  have hlfin : l / 2 ≠ ⊤ := ENNReal.div_ne_top hltop.ne two_ne_zero
  have hHfin : Hlim ≠ ⊤ := by
    dsimp only [Hlim, χ, Function.comp_apply]
    rw [ent_clipped_sq γ hF.aestronglyMeasurable hA]
    exact ENNReal.ofReal_ne_top
  have ht := ENNReal.Tendsto.const_mul (a := l / 2) hH (Or.inr hlfin)
  apply (ENNReal.lt_add_right (ENNReal.mul_ne_top hlfin hHfin)
    (ENNReal.ofReal_pos.mpr hε).ne').not_ge
  calc
    _ ≤ liminf E atTop + ENNReal.ofReal ε := add_le_add hlim le_rfl
    _ ≤ liminf (fun k => E k + ENNReal.ofReal ε) atTop := by
      simpa only [liminf_const] using
        ennreal_liminf_add_le E (fun _ => ENNReal.ofReal ε)
    _ ≤ liminf (fun k => l / 2 * H k) atTop :=
      liminf_le_liminf (Eventually.of_forall fun k => (hf (φ k)).2.2.2.2.le)
    _ = _ := ht.liminf_eq

/-- Joint convergence with every finite fluctuation block, convergence of the
first two moments and the lower bound on the Dirichlet form, on one sequence. -/
def SymmetricJointLimit (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (γ : Measure (ℕ → ℝ))
    (Ns : ℕ → ℕ) (f : (k : ℕ) → Config (Ns k) d → ℝ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  MemLp F 2 γ ∧ gaussForm (lamShift lam) γ F < ⊤ ∧
  (∀ (J : ℕ) (g : ℝ × (Fin J → ℝ) →ᵇ ℝ),
    Tendsto (fun k => ∫ X, g (f k X, fun n => fluct e (Ns k) n X) ∂gibbs V W (Ns k))
      atTop (𝓝 (∫ z, g (F z, fun n => z n) ∂γ))) ∧
  Tendsto (fun k => ∫ X, f k X ∂gibbs V W (Ns k)) atTop (𝓝 (∫ z, F z ∂γ)) ∧
  Tendsto (fun k => ∫ X, f k X ^ 2 ∂gibbs V W (Ns k)) atTop (𝓝 (∫ z, F z ^ 2 ∂γ)) ∧
  gaussForm (lamShift lam) γ F ≤ liminf (fun k => energy V W (Ns k) (f k)) atTop

section

variable (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    {μ : ProbabilityMeasure (Torus d)} (hμ : IsMinimizer V W μ)
    {e : ℕ → Torus d → ℝ} {lam : ℕ → ℝ} (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    {C : ℕ → ℕ → ℝ} (hC : IsInverseOfIPlus (Tmat W μ e) C)
    {γ : Measure (ℕ → ℝ)} (hγ : IsCenteredGaussianCov γ C)

include hd hyp hr hμ he hC hγ

set_option maxHeartbeats 2000000 in
/-- Once the joint law is fixed, the moment limits and the lower bound hold on
the entire sequence. Subsequence compactness supplies uniform integrability
whenever we pass to a further subsequence. -/
private theorem symmetric_joint_limit_of_law (Ns : ℕ → ℕ) (hNs : Tendsto Ns atTop atTop)
    (f : (k : ℕ) → Config (Ns k) d → ℝ)
    (hf : ∀ k, MemH1C (gibbs V W (Ns k)) (f k) ∧ IsSymmetric (f k))
    (hB : ∃ B : NNReal, ∀ k,
      (∫⁻ X, ENNReal.ofReal (f k X ^ 2) ∂gibbs V W (Ns k)) + energy V W (Ns k) (f k) ≤ B)
    (F : (ℕ → ℝ) → ℝ) (hF : MemLp F 2 γ)
    (hlaw : ∀ (J : ℕ) (g : ℝ × (Fin J → ℝ) →ᵇ ℝ),
      Tendsto (fun k => ∫ X, g (f k X, fun n => fluct e (Ns k) n X) ∂gibbs V W (Ns k))
        atTop (𝓝 (∫ z, g (F z, fun n => z n) ∂γ))) :
    SymmetricJointLimit V W e lam γ Ns f F := by
  have := hγ.1
  obtain ⟨B, hB⟩ := hB
  have hcompact := (form_liminf_of hd hyp hr hμ he hC hγ)
  let m := fun k => (∫ X, f k X ∂gibbs V W (Ns k), ∫ X, f k X ^ 2 ∂gibbs V W (Ns k))
  let mF := (∫ z, F z ∂γ, ∫ z, F z ^ 2 ∂γ)
  let E := fun k => energy V W (Ns k) (f k)
  have hsub : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → ∃ t : ℕ → ℕ,
      Tendsto (fun k => m (s (t k))) atTop (𝓝 mF) ∧
      gaussForm (lamShift lam) γ F ≤ liminf (fun k => E (s (t k))) atTop := by
    intro s hs
    obtain ⟨t, ht, G, hG, hlawG, hUI, hmean, hsq, -, -⟩ :=
      hcompact (fun k => Ns (s k)) (hNs.comp hs) (fun k => f (s k)) (fun k => hf (s k))
        ⟨B, fun k => hB (s k)⟩
    have hst : Tendsto (fun k => s (t k)) atTop atTop := hs.comp ht.tendsto_atTop
    have hmap : γ.map G = γ.map F := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
      rw [integral_map hG.aestronglyMeasurable.aemeasurable g.continuous.aestronglyMeasurable,
        integral_map hF.aestronglyMeasurable.aemeasurable g.continuous.aestronglyMeasurable]
      exact tendsto_nhds_unique (hlawG g)
        ((hlaw 0 (g.compContinuous ⟨Prod.fst, continuous_fst⟩)).comp hst)
    have hint : ∀ u : ℝ → ℝ, Continuous u → ∫ z, u (G z) ∂γ = ∫ z, u (F z) ∂γ := by
      intro u hu
      rw [← integral_map hG.aestronglyMeasurable.aemeasurable hu.aestronglyMeasurable,
        hmap, integral_map hF.aestronglyMeasurable.aemeasurable hu.aestronglyMeasurable]
    rw [hint (fun x => x) continuous_id] at hmean
    rw [hint (fun x => x ^ 2) (continuous_pow 2)] at hsq
    refine ⟨t, hmean.prodMk_nhds hsq, ?_⟩
    exact gaussForm_le_liminf_core hd hyp hr hμ he hC hγ
      (fun k => Ns (s (t k))) (hNs.comp hst) (fun k => f (s (t k)))
      (fun k => (hf (s (t k))).1) ⟨B, fun k => hB (s (t k))⟩ hUI F hF
      (fun J g => (hlaw J g).comp hst)
  have hmoment : Tendsto m atTop (𝓝 mF) := by
    refine tendsto_of_subseq_tendsto fun s hs => ?_
    obtain ⟨t, ht, -⟩ := hsub s hs
    exact ⟨t, ht⟩
  have hlim : gaussForm (lamShift lam) γ F ≤ liminf E atTop := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨s, hs, hsb⟩ := extraction_of_frequently_atTop
      (frequently_lt_of_liminf_lt (by isBoundedDefault) hb)
    obtain ⟨t, -, ht⟩ := hsub s hs.tendsto_atTop
    refine ht.trans ?_
    calc
      _ ≤ liminf (fun _ : ℕ => b) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => (hsb (t k)).le)
      _ = b := liminf_const b
  have hfin : liminf E atTop ≤ (B : ℝ≥0∞) := by
    calc
      _ ≤ liminf (fun _ : ℕ => (B : ℝ≥0∞)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => le_trans le_add_self (hB k))
      _ = _ := liminf_const _
  exact ⟨hF, (hlim.trans hfin).trans_lt ENNReal.coe_lt_top, hlaw,
    (continuous_fst.tendsto mF).comp hmoment,
    (continuous_snd.tendsto mF).comp hmoment, hlim⟩

set_option maxHeartbeats 2000000 in
/-- Proposition 6.1. The same extraction gives the joint limit and the form
lower bound for the original functions and for every Lipschitz composition. -/
theorem symmetric_joint_compactness (Ns : ℕ → ℕ) (hNs : Tendsto Ns atTop atTop)
    (f : (k : ℕ) → Config (Ns k) d → ℝ)
    (hf : ∀ k, MemH1C (gibbs V W (Ns k)) (f k) ∧ IsSymmetric (f k))
    (hB : ∃ B : NNReal, ∀ k,
      (∫⁻ X, ENNReal.ofReal (f k X ^ 2) ∂gibbs V W (Ns k)) + energy V W (Ns k) (f k) ≤ B) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : (ℕ → ℝ) → ℝ,
      SymmetricJointLimit V W e lam γ (fun k => Ns (φ k)) (fun k => f (φ k)) F ∧
      ∀ χ : ℝ → ℝ, (∃ L, LipschitzWith L χ) →
        SymmetricJointLimit V W e lam γ (fun k => Ns (φ k)) (fun k => χ ∘ f (φ k)) (χ ∘ F)) ∧
    Tendsto (fun N => lamSym V W N) atTop (𝓝 (lamG (lamShift lam) C)) := by
  have hG := (((prop_compactness hd hyp hr μ hμ).2 e lam he).2 C hC).2 γ hγ
  refine ⟨?_, hG.2.2.2⟩
  have := hγ.1
  obtain ⟨a₀, CF, -, hF⟩ := force_exponential hd hyp hr hμ
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr1
  obtain ⟨B0, hB0⟩ := prop_defective hd hyp hr r hrpos hr2
  obtain ⟨Cp, p, hp, hCp⟩ := reference_entropy hd hyp hr hμ
  obtain ⟨Q, hQ⟩ := exists_secondChaos_Tmat hyp hμ he
  have h21 := prop21Conclusion_of_equilibrium (prop_equilibrium hd hyp hr) hμ
  obtain ⟨φ, hφ, F, hF2, hlaw, hUI, hsq, hmean⟩ := gibbs_compactness_of hyp h21 he hQ
    ⟨Cp, p, hp, fun N hN => ⟨(hCp N hN).2.1, (hCp N hN).2.2⟩⟩ (CF := CF)
    (fun N hN ν h1 h2 h3 => ((hF N hN).2 ν h1 h2 h3).1) hrpos hB0 Ns hNs f hf hB
  -- `γ_∞ = γ`
  obtain ⟨_, hσ0, hσ⟩ := secOp_ge_of_prop21 hyp he h21
  have hT := Tmat_symm hyp hμ he
  have hS := (hasSum_Tmat_sq hyp hμ he).summable
  have hγeq : gammaInfOf W (μ : Measure (Torus d)) Q = γ :=
    eq_of_isCenteredGaussianCov (isCenteredGaussianCov_gammaInf hT hS hσ0 hσ hQ hC) hγ
  rw [hγeq] at hF2 hlaw hsq hmean
  obtain ⟨B, hBB⟩ := hB
  have hP : ∀ N, IsProbabilityMeasure (gibbs V W N) := fun N => gibbs_isProbabilityMeasure hyp N
  have hN := hNs.comp hφ.tendsto_atTop
  refine ⟨φ, hφ, F, ?_, ?_⟩
  · have hlim := gaussForm_le_liminf_core hd hyp hr hμ he hC hγ (fun k => Ns (φ k)) hN
      (fun k => f (φ k)) (fun k => (hf (φ k)).1) ⟨B, fun k => hBB (φ k)⟩ hUI F hF2 hlaw
    have hfin : liminf (fun k => energy V W (Ns (φ k)) (f (φ k))) atTop ≤ (B : ℝ≥0∞) := by
      calc
        _ ≤ liminf (fun _ : ℕ => (B : ℝ≥0∞)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => le_trans le_add_self (hBB (φ k)))
        _ = _ := liminf_const _
    exact ⟨hF2, (hlim.trans hfin).trans_lt ENNReal.coe_lt_top, hlaw, hmean, hsq, hlim⟩
  · rintro χ ⟨L, hχ⟩
    set c : ℝ := χ 0 ^ 2
    have hc0 : 0 ≤ c := sq_nonneg _
    set L2 : ℝ := 2 * (L : ℝ) ^ 2
    have hL20 : 0 ≤ L2 := by positivity
    -- the functions along the extraction
    set g : (k : ℕ) → Config (Ns (φ k)) d → ℝ := fun k => χ ∘ f (φ k)
    have hg1 : ∀ k, MemH1C (gibbs V W (Ns (φ k))) (g k) ∧
        energy V W (Ns (φ k)) (g k) ≤ (L : ℝ≥0∞) ^ 2 * energy V W (Ns (φ k)) (f (φ k)) :=
      fun k => memH1C_comp_lipschitz hyp (hf (φ k)).1 hχ
    have hpt : ∀ k X, ENNReal.ofReal (g k X ^ 2) ≤
        ENNReal.ofReal (2 * c) + ENNReal.ofReal L2 * ENNReal.ofReal (f (φ k) X ^ 2) :=
      fun k X => by
        rw [← ENNReal.ofReal_mul hL20, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          have := sq_lipschitz_le hχ (f (φ k) X); simp only [g, Function.comp_apply, c, L2]
          linarith)
    have hf2B : ∀ k, ∫⁻ X, ENNReal.ofReal (f k X ^ 2) ∂gibbs V W (Ns k) ≤ B := fun k =>
      le_trans le_self_add (hBB k)
    -- the `L²` + energy bound
    have hbound : ∃ B' : NNReal, ∀ k, (∫⁻ X, ENNReal.ofReal (g k X ^ 2) ∂gibbs V W (Ns (φ k))) +
        energy V W (Ns (φ k)) (g k) ≤ B' := by
      refine ⟨Real.toNNReal (2 * c) + (Real.toNNReal L2 + L ^ 2) * B, fun k => ?_⟩
      have h1 : ∫⁻ X, ENNReal.ofReal (g k X ^ 2) ∂gibbs V W (Ns (φ k)) ≤
          ENNReal.ofReal (2 * c) + ENNReal.ofReal L2 * B := by
        calc ∫⁻ X, ENNReal.ofReal (g k X ^ 2) ∂gibbs V W (Ns (φ k))
            ≤ ∫⁻ X, (ENNReal.ofReal (2 * c) + ENNReal.ofReal L2 *
                ENNReal.ofReal (f (φ k) X ^ 2)) ∂gibbs V W (Ns (φ k)) :=
              lintegral_mono (hpt k)
          _ = ENNReal.ofReal (2 * c) + ENNReal.ofReal L2 *
                ∫⁻ X, ENNReal.ofReal (f (φ k) X ^ 2) ∂gibbs V W (Ns (φ k)) := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal (2 * c) + ENNReal.ofReal L2 * B := by
              gcongr; exact hf2B _
      have h2 : energy V W (Ns (φ k)) (g k) ≤ (L : ℝ≥0∞) ^ 2 * B :=
        (hg1 k).2.trans (by gcongr; exact le_trans le_add_self (hBB _))
      calc _ ≤ ENNReal.ofReal (2 * c) + ENNReal.ofReal L2 * B + (L : ℝ≥0∞) ^ 2 * B :=
            add_le_add h1 h2
        _ = _ := by
            simp only [ENNReal.ofReal, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow]
            ring
    have hχF : MemLp (χ ∘ F) 2 γ := by
      have hdom : MemLp ((fun _ => |χ 0|) + fun z => (L : ℝ) * ‖F z‖) 2 γ :=
        (memLp_const (|χ 0|)).add (hF2.norm.const_mul (L : ℝ))
      refine hdom.of_le (hχ.continuous.comp_aestronglyMeasurable hF2.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      have h := hχ.dist_le_mul (F z) 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
      rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Function.comp_apply,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ |χ 0| + L * |F z|)]
      have := abs_sub_abs_le_abs_sub (χ (F z)) (χ 0)
      linarith
    have hlawg : ∀ (J : ℕ) (h : ℝ × (Fin J → ℝ) →ᵇ ℝ), Tendsto (fun k => ∫ X, h (g k X,
        fun n => fluct e (Ns (φ k)) n X) ∂gibbs V W (Ns (φ k))) atTop
          (𝓝 (∫ z, h ((χ ∘ F) z, fun n => z n) ∂γ)) := fun J h => by
      exact hlaw J (h.compContinuous ⟨fun q => (χ q.1, q.2),
        (hχ.continuous.comp continuous_fst).prodMk continuous_snd⟩)
    exact symmetric_joint_limit_of_law hd hyp hr hμ he hC hγ (fun k => Ns (φ k)) hN g
      (fun k => ⟨(hg1 k).1, fun σ X => congrArg χ ((hf (φ k)).2 σ X)⟩)
      hbound (χ ∘ F) hχF hlawg

end

end SharpLSI
