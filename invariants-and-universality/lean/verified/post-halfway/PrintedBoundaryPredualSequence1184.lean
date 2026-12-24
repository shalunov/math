import PrintedBanachLatticePrincipalBands1185
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module

noncomputable section
open Set Filter
open scoped Topology
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Bounded predual separation by a sequence cannot distinguish an original
evaluation-attaining boundary from its containing norm-bounded dual set. -/
theorem rk_boundary_sequence [CompleteSpace Z]
    (K D : Set (StrongDual ℝ Z)) (hDK : D ⊆ K)
    (hD : ∀ z : Z,∃ e∈D,∀ u∈K,u z≤e z)
    {u : StrongDual ℝ Z} (hu : u∈K) {M B a c : ℝ}
    (hM : 0≤M) (hK : ∀ e∈K,‖e‖≤M)
    (z : ℕ → Z) (hz : ∀ n,‖z n‖≤B) (hza : ∀ n,c≤u (z n))
    (hca : a<c) (hDe : ∀ e∈D,∀ᶠ n in atTop,e (z n)≤a) : False := by
  let E (y : Z) : StrongDual ℝ Z := Classical.choose (hD y)
  have ED (y : Z) : E y∈D := (Classical.choose_spec (hD y)).1
  let F (y : Z) := E y y
  have Fmax (y : Z) (v : StrongDual ℝ Z) (hv : v∈K) : v y≤F y :=
    (Classical.choose_spec (hD y)).2 v hv
  have EK (y : Z) : E y∈K := hDK (ED y)
  have hf0 : F 0=0 := map_zero _
  have hnorm (v : StrongDual ℝ Z) (y : Z) (hv : v∈K) : v y≤M*‖y‖ := by
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ v.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hK v hv) (norm_nonneg y)))
  have hmod (x y : Z) : F x-F y≤M*‖x-y‖ := by
    calc
      F x-F y ≤ E x x-E x y := sub_le_sub_left (Fmax y (E x) (EK x)) _
      _ = E x (x-y) := (map_sub _ _ _).symm
      _ ≤ _ := hnorm _ _ (EK x)
  have hF (x y : Z) : ‖F x-F y‖≤M*‖x-y‖ := by
    rw [Real.norm_eq_abs,abs_le]
    refine ⟨?_,hmod x y⟩
    have h := hmod y x
    rw [norm_sub_rev] at h
    linarith only [h]
  have hFcont : Continuous F :=
    (LipschitzWith.of_dist_le_mul (K:=⟨M,hM⟩)
      (fun x y=>by rw [dist_eq_norm,dist_eq_norm]; exact hF x y)).continuous
  have hFconv (x y : Z) (r t : ℝ) (hr : 0≤r) (ht : 0≤t) :
      F (r•x+t•y)≤r*F x+t*F y := by
    let v := E (r•x+t•y)
    have hv : v∈K := EK _
    change v (r•x+t•y)≤_
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Fmax x v hv) hr)
      (mul_le_mul_of_nonneg_left (Fmax y v hv) ht)
  let C (n : ℕ) := convexHull ℝ (z '' Ici n)
  have hC (n : ℕ) : Convex ℝ (C n) := convex_convexHull _ _
  have Cz (n : ℕ) : z n ∈ C n := subset_convexHull ℝ _ ⟨n,mem_Ici.mpr (le_refl n),rfl⟩
  have Csub (n : ℕ) : C (n+1) ⊆ C n :=
    convexHull_mono (image_mono fun _ hj=> (Nat.le_succ n).trans hj)
  have Cnorm (n : ℕ) {y : Z} (hy : y∈C n) : ‖y‖≤B := by
    have hi : C n ⊆ Metric.closedBall (0 : Z) B := convexHull_min
      (by rintro _ ⟨m,_,rfl⟩; simpa only [Metric.mem_closedBall,dist_zero_right] using hz m)
      (convex_closedBall _ _)
    simpa only [Metric.mem_closedBall,dist_zero_right] using hi hy
  have Cval (n : ℕ) (v : StrongDual ℝ Z) (t : ℝ) (hb : ∀ m≥n,v (z m)≤t)
      {y : Z} (hy : y∈C n) : v y≤t := by
    have hi : C n ⊆ {p | v p≤t} :=
      convexHull_min (by rintro _ ⟨m,hm,rfl⟩; exact hb m hm)
        (convex_halfSpace_le v.toLinearMap.isLinear t)
    exact hi hy
  have Cge (n : ℕ) {y : Z} (hy : y∈C n) : c≤u y := by
    have hi : C n ⊆ {p | c≤u p} :=
      convexHull_min (by rintro _ ⟨m,_,rfl⟩; exact hza m)
        (convex_halfSpace_ge u.toLinearMap.isLinear c)
    exact hi hy
  let w (n : ℕ) : ℝ := (1/2 : ℝ)^n
  let δ := (c-a)/4
  have hδ : 0<δ := by dsimp [δ]; linarith only [hca]
  have hw (n : ℕ) : 0<w n := pow_pos (by norm_num) _
  have hw0 : w 0=1 := pow_zero _
  have hws (n : ℕ) : w (n+1)=w n/2 := by
    dsimp only [w]; rw [pow_succ]; ring
  have choose (n : ℕ) (s : Z) : ∃ g∈C n,∀ y∈C n,
      F (s+w n•g)≤F (s+w n•y)+δ*(w n)^2/3 := by
    let J := (fun y=>F (s+w n•y)) '' C n
    have hne : J.Nonempty := ⟨_,⟨z n,Cz n,rfl⟩⟩
    have hlo : BddBelow J := by
      refine ⟨u s+w n*c,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      refine le_trans ?_ (Fmax _ u hu)
      simp only [map_add,map_smul,smul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (Cge n hy) (hw n).le) _
    have he : 0<δ*(w n)^2/3 := div_pos (mul_pos hδ (pow_pos (hw n) _)) (by norm_num)
    have hil : sInf J < sInf J+δ*(w n)^2/3 := lt_add_of_pos_right _ he
    obtain ⟨_,⟨g,hg,rfl⟩,hi⟩ := exists_lt_of_csInf_lt hne hil
    refine ⟨g,hg,fun y hy=>hi.le.trans ?_⟩
    exact add_le_add_left (csInf_le hlo ⟨y,hy,rfl⟩) _
  let chooseG (n : ℕ) (s : Z) := Classical.choose (choose n s)
  let s : ℕ → Z := Nat.rec 0 (fun n old=>old+w n•chooseG n old)
  let g (n : ℕ) := chooseG n (s n)
  have hs0 : s 0=0 := rfl
  have step (n : ℕ) : s (n+1)=s n+w n•g n := rfl
  have hg (n : ℕ) : g n∈C n := (Classical.choose_spec (choose n (s n))).1
  have happrox (n : ℕ) (y : Z) (hy : y∈C n) :
      F (s (n+1))≤F (s n+w n•y)+δ*(w n)^2/3 :=
    (Classical.choose_spec (choose n (s n))).2 y hy
  let d (n : ℕ) := F (s (n+1))-F (s n)
  have d0 : c≤d 0 := by
    rw [show d 0 = F (g 0) by simp only [d,step,hs0,hw0,one_smul,zero_add,hf0,sub_zero]]
    exact (Cge 0 (hg 0)).trans (Fmax _ u hu)
  have dnext (n : ℕ) : d n/2-δ*(w n)^2/2≤d (n+1) := by
    have hh : (2/3 : ℝ)•g n+(1/3 : ℝ)•g (n+1) ∈ C n :=
      hC n (hg n) (Csub n (hg (n+1))) (by norm_num) (by norm_num) (by norm_num)
    have heq : s n+w n•((2/3 : ℝ)•g n+(1/3 : ℝ)•g (n+1)) =
        (1/3 : ℝ)•s n+(2/3 : ℝ)•s (n+2) := by
      rw [show n+2=(n+1)+1 by rfl,step (n+1),step n,hws n]
      module
    have h := happrox n _ hh
    rw [heq] at h
    have h' := hFconv (s n) (s (n+2)) (1/3) (2/3) (by norm_num) (by norm_num)
    change (F (s (n+1))-F (s n))/2-δ*(w n)^2/2 ≤
      F (s (n+2))-F (s (n+1))
    linarith only [h,h']
  have lower (n : ℕ) : w n*(c-2*δ)+2*δ*(w n)^2≤d n := by
    induction n with
    | zero =>
      rw [hw0]
      linarith only [d0]
    | succ n ih =>
      rw [hws n]
      have h := dnext n
      linarith only [ih,h,mul_comm δ (w n^2)]
  have hstrict (n : ℕ) : w n*a<d n := by
    refine lt_of_lt_of_le ?_ (lower n)
    have hc : a<c-2*δ := by dsimp [δ]; linarith only [hca]
    exact (mul_lt_mul_of_pos_left hc (hw n)).trans_le
      (le_add_of_nonneg_right (by positivity))
  have hsum : Summable (fun n=>w n•g n) := by
    have hgeo : Summable w := summable_geometric_of_abs_lt_one (by norm_num)
    refine (hgeo.mul_right B).of_norm_bounded ?_
    intro n
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hw n)]
    exact mul_le_mul_of_nonneg_left (Cnorm n (hg n)) (hw n).le
  have hsn (n : ℕ) : s n= ∑ i ∈ Finset.range n,w i•g i := by
    induction n with
    | zero => simp only [hs0,Finset.range_zero,Finset.sum_empty]
    | succ n hn => rw [step n,hn,Finset.sum_range_succ]
  let l := ∑' n,w n•g n
  have hs : Tendsto s atTop (𝓝 l) := by
    simpa only [← hsn] using hsum.hasSum.tendsto_sum_nat
  let e := E l
  let T (n : ℕ) := F (s n)-e (s n)
  have hT (n : ℕ) : 0≤T n := sub_nonneg.mpr (Fmax _ e (EK l))
  have ht0 : Tendsto T atTop (𝓝 0) := by
    have ht := (hFcont.tendsto _ |>.comp hs).sub (e.continuous.tendsto _ |>.comp hs)
    change Tendsto T atTop (𝓝 (F l-e l)) at ht
    have hz : F l-e l=0 := sub_self (e l)
    rwa [hz] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hDe e (ED l))
  have inc (n : ℕ) (hn : N≤n) : T n<T (n+1) := by
    have hb : e (g n)≤a := Cval n e a (fun m hm=>hN m (hn.trans hm)) (hg n)
    have hl := mul_le_mul_of_nonneg_left hb (hw n).le
    have hh := hstrict n
    change F (s n)-e (s n)<F (s (n+1))-e (s (n+1))
    have he : e (s (n+1))=e (s n)+w n*e (g n) := by
      rw [step]
      simp only [map_add,map_smul,smul_eq_mul]
    rw [he]
    change w n*a<F (s (n+1))-F (s n) at hh
    linarith only [hl,hh]
  have lpos : 0<T (N+1) := (hT N).trans_lt (inc N le_rfl)
  have lb : ∀ᶠ n in atTop,T (N+1)≤T n := eventually_atTop.2 ⟨N+1,fun n hn=>by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (inc n ((Nat.le_succ N).trans hn)).le⟩
  exact lpos.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds ht0 lb)

#print axioms rk_boundary_sequence
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end
