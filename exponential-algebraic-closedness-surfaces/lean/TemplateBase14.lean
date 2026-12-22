module
public import Triangle14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open Exact14 Geo SurfaceCount SurfaceSigns
variable {b : Bool} {I : Type} [Fintype I]

theorem gather_bank {J : Type} [Fintype J] {n r B : ℕ} {num : J → ℕ}
    (S : J → Set (Space n)) (W : J → Set (Space 2 → Space n)) {X : Set (Space n)}
    (h : ∀ i, Guard (W i) r (num i) B (S i)) (hsub : ∀ i, S i ⊆ X)
    (hc : ∀ z ∈ X, ∃ i, z ∈ S i) :
    Guard {g | ∃ j, g ∈ W j} r (Fintype.card (Σ i, Fin (num i))) B X := by
  classical
  choose f hg he using h
  let e := Fintype.equivFin (Σ i, Fin (num i))
  refine ⟨fun i => f (e.symm i).1 (e.symm i).2,fun i => hg _ _,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := hc _ hz
  obtain ⟨k,hw,hin,t,ht,et⟩ := he i _ hi
  have hfun := congrArg (fun w : Σ i, Fin (num i) => f w.1 w.2) (e.symm_apply_apply ⟨i,k⟩)
  refine ⟨e ⟨i,k⟩,⟨i,?_⟩,?_,t,ht,?_⟩
  · change f (e.symm (e ⟨i,k⟩)).1 (e.symm (e ⟨i,k⟩)).2 ∈ W i
    rw [hfun]; exact hw
  · intro u hu
    change f (e.symm (e ⟨i,k⟩)).1 (e.symm (e ⟨i,k⟩)).2 u ∈ X
    rw [hfun]; exact hsub i (hin _ hu)
  exact (congrFun hfun t).trans et
theorem planar_tri {F : (I → ℝ) → Set (Space 2)} (u : Scalar b) (hf : Format b F)
    {r : ℕ} (hr : 0 < r) :
    ∃ W : Set (Space 2 → Space 2), Catalogue b W ∧ (∀ g ∈ W, Triangular g) ∧
      ∃ K B : ℕ, ∀ x, (∀ z ∈ F x, inBox z) → Guard W r K B (F x) := by
  classical
  let P := vertical F
  have hp : Test b P := vertical_form hf
  obtain ⟨N,hN⟩ := rim_bound u hp
  obtain ⟨p,H,number⟩ := ranks N (R := fun d _ t => rim P d t)
    (fun hd _ ht => rim_test hp hd ht)
  let J := Fin N × Fin N
  let Z := fun (i : J) => three (p i.1) (p i.2)
  let allowed := fun (i : J) x t => admissible F x (Z i x t)
  let S := fun (i : J) x => swept (Span (Z i x) (allowed i x))
  have hZ (i : J) : Curve b (Z i) := three_curve (H _) (H _)
  choose num bound he using fun i : J => strip (P := allowed i) u (hZ i) (adm_test hf (hZ i)) hr
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  let C := fun i : J => rawCharts (walk (Z i)) r
  refine ⟨{g | ∃ i, g ∈ C i},finite_union C (fun i => raw_catalogue (walk_form (hZ i)) r),(fun g ⟨i,hi⟩ => raw_tri hi),Fintype.card (Σ i, Fin (num i)),B,fun x hb => ?_⟩
  have hs (i : J) : S i x ⊆ F x := by
    rintro _ ⟨_,⟨t,_,h,rfl⟩,v,hv,rfl⟩
    exact h.2 _ hv
  refine gather_bank (num := num) (fun i => S i x) C
    (fun i => (he i x (fun t ht => ht.1)).increase (hB (mem_range_self i))) hs ?_
  intro z hz
  let d := field x (z 0)
  let τ := (z 0+1)/2
  have h0 := abs_le.mp (hb z hz 0)
  have h1 := abs_le.mp (hb z hz 1)
  have ht : τ ∈ Icc (0:ℝ) 1 := by constructor <;> unfold τ <;> linarith
  have et : Exact14.axis τ = z 0 := by unfold Exact14.axis τ; ring
  have ez : ![z 0,z 1] = z := by funext j; fin_cases j <;> rfl
  have H0 : P d (z 1) := by change ![z 0,z 1] ∈ F x; rwa [ez]
  have mk (i j : Fin N) {a e v : ℝ} (eqi : p i d 0 = a) (eqj : p j d 0 = e)
      (hl : a ∈ Icc (-1:ℝ) 1) (hh : e ∈ Icc (-1:ℝ) 1)
      (allv : ∀ s ∈ Ioo (0:ℝ) 1, P d ((1-s)*a+s*e)) (hv : v ∈ Ioo (0:ℝ) 1)
      (ev : (1-v)*a+v*e = z 1) : z ∈ S (i,j) x := by
    let w : Space 3 := ![z 0,a,e]
    have hZw : Z (i,j) x τ = w := by
      change ![Exact14.axis τ,p i (field x (Exact14.axis τ)) 0,p j (field x (Exact14.axis τ)) 0] = _
      rw [et]; change ![z 0,p i d 0,p j d 0] = w; rw [eqi,eqj]
    have active : allowed (i,j) x τ := by
      change admissible F x (Z (i,j) x τ)
      rw [hZw]
      constructor
      · intro k
        fin_cases k
        · exact hb z hz 0
        · exact abs_le.mpr hl
        exact abs_le.mpr hh
      intro s hS
      exact allv s hS
    refine ⟨w,⟨τ,ht,active,hZw⟩,v,hv,?_⟩
    change ![z 0,(1-v)*a+v*e] = z
    rwa [ev]
  rcases rim_or_interval (P := P) (hN d) h1 H0 with h|⟨a,e,ha,he,hal,hel,ht',hevery⟩
  · obtain ⟨i,hi⟩ := number d 0 (hN d) (z 1) h
    refine ⟨(i,i),mk i i hi hi h1 h1 ?_ (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) (by ring)⟩
    intro s _
    rw [show (1-s)*z 1+s*z 1 = z 1 by ring]
    exact H0
  obtain ⟨i,hi⟩ := number d 0 (hN d) _ ha
  obtain ⟨j,hj⟩ := number d 0 (hN d) _ he
  let v := (z 1-a)/(e-a)
  have hpos : 0 < e-a := sub_pos.mpr (ht'.1.trans ht'.2)
  have hv : v ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr ht'.1) hpos,(div_lt_one hpos).mpr (by linarith [ht'.2])⟩
  have ev := div_mul_cancel₀ (z 1-a) hpos.ne'
  refine ⟨(i,j),mk i j hi hj hal hel ?_ hv (by unfold v; linarith only [ev,show
    (1-(z 1-a)/(e-a))*a+(z 1-a)/(e-a)*e = a + (z 1-a)/(e-a)*(e-a) by ring])⟩
  intro s hs
  apply hevery
  have hsmall := mul_lt_mul_of_pos_right hs.2 hpos
  exact ⟨by nlinarith [mul_pos hs.1 hpos],by nlinarith⟩

theorem planar {F : (I → ℝ) → Set (Space 2)} (u : Scalar b) (hf : Format b F)
    {r : ℕ} (hr : 0 < r) :
    ∃ W : Set (Space 2 → Space 2), Catalogue b W ∧
      ∃ K B : ℕ, ∀ x, (∀ z ∈ F x, inBox z) → Guard W r K B (F x) := by
  obtain ⟨W,hw,_,h⟩ := planar_tri u hf hr
  exact ⟨W,hw,h⟩

def halfCharts {n : ℕ} (W : Set (Space 2 → Space n)) :=
  {h | ∃ f ∈ W, ∃ s : Fin 2 → Option Bool, h = f ∘ shrink s}

def Bank.half {b n} (D : Bank b 2 n) (s : Fin 2 → Option Bool) : Bank b 2 n where
  Param := D.Param
  finite := D.finite
  eval := fun q => D.eval q ∘ shrink s
  form := by
    intro j α U x u y hx hu hy
    apply D.form j hx _ hy
    intro k
    exact Ruled.add_term (c (halfOffset (s k))) (Ruled.mul_term (c (halfSlope (s k))) (hu k))

theorem half_catalogue {n : ℕ} {W : Set (Space 2 → Space n)} (h : Catalogue b W) :
    Catalogue b (halfCharts W) := by
  classical
  obtain ⟨N,D,hD⟩ := h
  let J := Fin N × (Fin 2 → Option Bool)
  let e := Fintype.equivFin J
  refine ⟨_,fun i => (D (e.symm i).1).half (e.symm i).2,?_⟩
  rintro g ⟨f,hf,s,rfl⟩
  obtain ⟨i,q,hq⟩ := hD _ hf
  refine ⟨e (i,s),?_⟩
  have he (w : J) (hw : w = (i,s)) : ∃ p, ((D w.1).half w.2).eval p = f ∘ shrink s := by
    subst w
    exact ⟨q,congrArg (fun a => a ∘ shrink s) hq⟩
  exact he _ (e.symm_apply_apply _)

def DoubleGuard {n : ℕ} (W : Set (Space 2 → Space n)) (r K B : ℕ) (X : Set (Space n)) :=
  ∃ g : Fin K → Space 2 → Space n, (∀ i j, JetBound r B (fun u => g i u j)) ∧
    ∀ z ∈ X, ∃ i, g i ∈ W ∧ (∀ u, twice u → g i u ∈ X) ∧ ∃ u, cube u ∧ g i u = z

theorem double_trace {n r K B : ℕ} {W : Set (Space 2 → Space n)} {X : Set (Space n)}
    (h : Guard W r K B X) : DoubleGuard (halfCharts W) r (K*9) B X := by
  classical
  obtain ⟨g,hg,hc⟩ := h
  let J := Fin K × (Fin 2 → Option Bool)
  have card : Fintype.card J = K*9 := by simp [J]
  let e := (Fintype.equivFin J).trans (finCongr card)
  refine ⟨fun i => g (e.symm i).1 ∘ shrink (e.symm i).2,?_,?_⟩
  · intro i j; exact shrink_jet (hg _ _) _
  intro z hz
  obtain ⟨i,hw,hi,t,ht,et⟩ := hc _ hz
  obtain ⟨s,v,hv,es⟩ := shrink_cover ht
  refine ⟨e (i,s),⟨g i,hw,s,?_⟩,?_,v,hv,?_⟩
  · simp only [e.symm_apply_apply]
  · intro u hu
    simp only [e.symm_apply_apply,Function.comp_apply]
    exact hi _ (shrink_inside hu)
  simp only [e.symm_apply_apply,Function.comp_apply,es,et]

/-- Each selected root/derivative-sign branch has a genuine doubled-square
cover coming from a finite bank of *fixed semialgebraic graph formulas*.
In particular the bank precedes every real base/branch parameter. -/
theorem signed_formula_bases {r : ℕ} (q : Equation I 2) (j : Fin 3)
    (W : Finset (List (Fin 2))) (s : W → Fin 3) (hr : 0 < r) :
    ∃ N : ℕ, ∃ g : Fin N → (I → ℝ) → Space 2 → ℝ, (∀ i, SliceGraph false (g i)) ∧
      (∀ x z, z ∈ signPiece q j W s x → ∃ i, g i x (baseAt (orientation j) z) = z (orientation j 0)) ∧
      ∀ i, ∃ maps : Set (Space 2 → Space 2), Catalogue false maps ∧
        ∃ num B, ∀ x, DoubleGuard maps r num B (branchDomain (orientation j) (signPiece q j W s) (g i) x) := by
  obtain ⟨N,g,hg,hc,_⟩ := signed_bases q j W s hr
  refine ⟨N,g,hg,hc,fun i => ?_⟩
  let e := orientation j
  let F := signPiece q j W s
  obtain ⟨maps,hm,num,B,h⟩ := Trace14.planar scalar_false (domain_form e (pieceFormat q j W s) (hg i)) hr
  refine ⟨halfCharts maps,half_catalogue hm,num*9,B,fun x => double_trace (h x ?_)⟩
  intro v hv l
  have H := (show putL e (v,g i x v) ∈ F x from hv).1.1.1 (e l.succ)
  simpa only [putL_coord,Local.put,Fin.cons_succ] using H
end EAC.ResultI.Count.HP.Uniform.Trace14
end
