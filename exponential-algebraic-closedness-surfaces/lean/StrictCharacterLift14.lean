module
public import StrictCharacterInput14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n d : ℕ}

/-- A single choice among finitely many numerator/denominator exponent
pairs applies along an infinite sequence of common scales for *all* toric
coordinates. Along this sequence the scaled logarithms converge to the
claimed finite rational-linear lift. -/
theorem finite_label_character_lift {W : Set (Point n)} (hc : ClosedG W) (hir : Irred W)
    (B : Rows d n) (dom : Dominant W (fun p => monMap B p.2))
    (P : Fin n → MvPolynomial (Fin (d+1)) ℂ) (hn : ∀ j, P j ≠ 0)
    (he : ∀ j p, p ∈ W → eval (Fin.cons (p.2 j) (monMap B p.2)) (P j) = 0)
    {v : Fin d → ℝ} (hv : v ∈ genericRates d) :
    ∃ L : ∀ j, ↥(P j).support × ↥(P j).support,
      let w := fun j => liftSlope (L j).1.val (L j).2.val v
      w ∈ Trop W ∧ realRows B w = v := by
  classical
  obtain ⟨c,p,hp,hlog⟩ := prescribed_log_characters hc hir B dom v
  let k (m : ℕ) := (m:ℝ)+1
  let Z (m : ℕ) := logvec (p (m+1)).2
  have pos (m) : 0 < k m := by dsimp [k]; positivity
  have top : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have base (m i) : Real.log ‖monMap B (p (m+1)).2 i‖ = c i + k m*v i := by simpa [k,Z] using hlog (m+1) i
  let J := fun j => ↥(P j).support
  let Label := ∀ j, J j × J j
  let D (a b : Fin (d+1) →₀ ℕ) := delta a b
  let C (j : Fin n) (a b : Fin (d+1) →₀ ℕ) :=
    Real.log ‖(P j).coeff a‖ - Real.log ‖(P j).coeff b‖ + wt (tailRow a b) c
  let Conf (L : Label) (m : ℕ) := ∀ j, let a := (L j).1.val; let b := (L j).2.val
    a ≠ b ∧ |C j a b + D a b*(Z m j) + k m*wt (tailRow a b) v| ≤ Real.log (P j).support.card
  have choice (m) : ∃ L, Conf L m := by
    have one (j : Fin n) : ∃ q : J j × J j, let a := q.1.val; let b := q.2.val
      a ≠ b ∧ |C j a b+D a b*(Z m j)+ k m*wt (tailRow a b) v| ≤ Real.log (P j).support.card := by
      let z : Vec (d+1) := Fin.cons ((p (m+1)).2 j) (monMap B (p (m+1)).2)
      have tor : Torus z := fun i => Fin.cases (hc.1 _ (hp _) j) (fun l => mon_torus B (hc.1 _ (hp _)) l) i
      obtain ⟨a,ha,b,hb,ab,sl⟩ := polynomial_slab (P j) (hn j) z tor (he j _ (hp _))
      have logz : logvec z = Fin.cons (Z m j) (fun i => c i+k m*v i) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact base m i
      refine ⟨(⟨a,ha⟩,⟨b,hb⟩),ab,?_⟩
      have hform := slab_formula a b c v (Z m j) (k m)
      change |C j a b + D a b * (Z m j) + k m*wt (tailRow a b) v| ≤ _
      rw [logz] at sl
      convert sl using 2 <;> dsimp [C,D] <;> linarith
    choose L hL using one
    exact ⟨L,hL⟩
  obtain ⟨L,hL⟩ := frequently_exists.mp ((Eventually.of_forall choice).frequently (f := atTop))
  obtain ⟨φ,ht,H⟩ := exists_seq_forall_of_frequently hL
  let b (m) := (k (φ m))⁻¹
  have bt : Tendsto b atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (top.comp ht)
  have bp (m) : 0 < b m := inv_pos.mpr (pos _)
  let w (j : Fin n) := liftSlope (L j).1.val (L j).2.val v
  have rates (j : Fin n) : Tendsto (fun m => b m * Z (φ m) j) atTop (𝓝 (w j)) := by
    let a := (L j).1.val
    let q := (L j).2.val
    let t := wt (tailRow a q) v
    have slope := affine_rate (k ∘ φ) (fun m => Z (φ m) j) (fun _ => pos _) (top.comp ht)
      (C j a q) (D a q) t (Real.log (P j).support.card) (fun m => (H m j).2)
    have nz : D a q ≠ 0 := by
      intro eq
      have e : a 0 = q 0 := by exact_mod_cast sub_eq_zero.mp (show (a 0:ℝ) - q 0 = 0 from eq)
      have sn : t ≠ 0 := separate_tail hv (H 0 j).1 e
      rw [eq] at slope
      simp only [zero_mul,zero_add] at slope
      exact sn (tendsto_nhds_unique tendsto_const_nhds slope)
    have val := (slope.sub_const t).div_const (D a q)
    simpa [b,w,liftSlope,a,q,t,D,Function.comp_def,nz] using val
  have inT := log_limit (fun m => p (φ m+1)) (fun _ => hp _) (fun _ => hc.1 _ (hp _)) b bp bt w
    (tendsto_pi_nhds.mpr rates)
  refine ⟨L,inT,funext fun i => ?_⟩
  have H1 := (bt.mul_const (c i)).add_const (v i)
  rw [zero_mul,zero_add] at H1
  have lm : Tendsto (fun m => b m • Z (φ m)) atTop (𝓝 w) := tendsto_pi_nhds.mpr rates
  let f : (Fin n → ℝ) → ℝ := fun z => realRows B z i
  have ct : Continuous f := (continuous_apply i).comp (realRows B).toContinuousLinearMap.continuous
  refine tendsto_nhds_unique (ct.continuousAt.tendsto.comp lm) (H1.congr fun m => ?_)
  change _ = realRows B (b m • Z (φ m)) i
  rw [map_smul,Pi.smul_apply,smul_eq_mul,realRows_coord,← log_chi (B i) _ (hc.1 _ (hp _))]
  change _ = b m * Real.log ‖monMap B (p (φ m+1)).2 i‖
  rw [base]
  simp [b,ne_of_gt (pos _),mul_add,mul_assoc]


end EAC.ResultI.StrictCone
end
