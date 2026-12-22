module
public import StrictRateBases14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n d : ℕ}

def delta (a b : Fin (d+1) →₀ ℕ) : ℝ := (a 0:ℝ) - b 0

def liftSlope (a b : Fin (d+1) →₀ ℕ) (v : Fin d → ℝ) :=
  -wt (tailRow a b) v / delta a b

theorem affine_rate {l : Filter I} (k x : I → ℝ) (pos : ∀ j, 0 < k j)
    (atop : Tendsto k l atTop) (C D V M : ℝ) (bound : ∀ j, |C + D*x j + k j*V| ≤ M) :
    Tendsto (fun j => D*((k j)⁻¹*x j)+V) l (𝓝 0) := by
  have hz : Tendsto (fun j => (k j)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp atop
  have he : Tendsto (fun j => (k j)⁻¹*(C+D*x j+k j*V)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _)
      (fun j => (show |(k j)⁻¹*(C+D*x j+k j*V)| ≤ (k j)⁻¹*M by
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (pos j).le)]
        exact mul_le_mul_of_nonneg_left (bound j) (inv_nonneg.mpr (pos j).le)))
    simpa using hz.mul_const M
  have sub := he.sub (hz.mul_const C)
  simp only [zero_mul,sub_zero] at sub
  apply sub.congr
  intro j
  field_simp [(pos j).ne']
  ring

theorem slab_formula (a b : Fin (d+1) →₀ ℕ) (c v : Fin d → ℝ) (x k : ℝ) :
    monWeight a (Fin.cons x (fun i => c i + k*v i)) -
    monWeight b (Fin.cons x (fun i => c i + k*v i)) =
      wt (tailRow a b) c + delta a b*x + k*wt (tailRow a b) v := by
  have one (h : Fin (d+1) →₀ ℕ) :
      monWeight h (Fin.cons x (fun i => c i+k*v i)) =
        (h 0:ℝ)*x + (∑ i : Fin d, (h i.succ:ℝ)*c i) + k*∑ i : Fin d, (h i.succ:ℝ)*v i := by
    simp only [monWeight,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    rw [add_assoc]
    congr 2
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [one a,one b]
  simp only [wt,tailRow,Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,delta]
  ring

/-- A single choice among finitely many numerator/denominator exponent
pairs applies along an infinite sequence of common scales for *all* toric
coordinates. Along this sequence the scaled logarithms converge to the
claimed finite rational-linear lift. -/
theorem finite_label_lift {W : Set (Point n)} (hc : ClosedG W) (hir : Irred W)
    (s : Fin d ↪ Fin n) (dom : Dominant W (fun p j => p.2 (s j)))
    (P : Fin n → MvPolynomial (Fin (d+1)) ℂ) (hn : ∀ j, P j ≠ 0)
    (he : ∀ j p, p ∈ W → eval (Fin.cons (p.2 j) (fun i => p.2 (s i))) (P j) = 0)
    {v : Fin d → ℝ} (hv : v ∈ genericRates d) :
    ∃ L : ∀ j, ↥(P j).support × ↥(P j).support,
      let w := fun j => liftSlope (L j).1.val (L j).2.val v
      w ∈ Trop W ∧ ∀ i, w (s i) = v i := by
  classical
  obtain ⟨c,p,hp,hlog⟩ := prescribed_log_coordinates hc hir s dom v
  let k (m : ℕ) := (m:ℝ)+1
  let Z (m : ℕ) := logvec (p (m+1)).2
  have pos (m) : 0 < k m := by dsimp [k]; positivity
  have top : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have base (m i) : Z m (s i) = c i + k m*v i := by simpa [k,Z] using hlog (m+1) i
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
      let z : Vec (d+1) := Fin.cons ((p (m+1)).2 j) (fun i => (p (m+1)).2 (s i))
      have tor : Torus z := fun i => Fin.cases (hc.1 _ (hp _) j) (fun l => hc.1 _ (hp _) (s l)) i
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
  refine ⟨L,inT,fun i => ?_⟩
  have H1 := (bt.mul_const (c i)).add_const (v i)
  rw [zero_mul,zero_add] at H1
  refine tendsto_nhds_unique (rates (s i)) (H1.congr fun m => ?_)
  rw [base]
  simp [b,ne_of_gt (pos _),mul_add,mul_assoc]

end EAC.ResultI.StrictCone
end
