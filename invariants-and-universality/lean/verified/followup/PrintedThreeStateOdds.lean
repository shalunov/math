module
public import PrintedDecisionVertexCriterion
import all PrintedDecisionVertexCriterion
public section
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section ThreeStateQuadrilateral
local notation "Δ₃" => FinitePosteriorSimplex (Fin 3)

def threeStateRow (a b c : ℝ) : Fin 3→ℝ :=
  Fin.cases a (Fin.cases b (fun _=>c))

theorem threeStateRow_zero (a b c : ℝ) : threeStateRow a b c 0=a := by unfold threeStateRow; rfl
theorem threeStateRow_one (a b c : ℝ) : threeStateRow a b c 1=b := by unfold threeStateRow; rfl
theorem threeStateRow_two (a b c : ℝ) : threeStateRow a b c 2=c := by unfold threeStateRow; rfl

theorem threeState_sum (f : Fin 3→ℝ) : ∑ i,f i=f 0+f 1+f 2 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change f 0+(f 1+f 2)=f 0+f 1+f 2
  ring

def threeStateBoxRay (r s : ℝ) : Fin 3→ℝ :=
  threeStateRow (r/(r+1+s)) (1/(r+1+s)) (s/(r+1+s))

theorem threeStateBoxRay_probability (r s : ℝ) (hr : 0≤r) (hs : 0≤s) :
    threeStateBoxRay r s∈finitePosteriorSet (Fin 3) := by
  have hd : 0<r+1+s := by linarith
  refine ⟨fun i=>?_,?_⟩
  · fin_cases i
    · exact div_nonneg hr hd.le
    · exact div_nonneg zero_le_one hd.le
    · exact div_nonneg hs hd.le
  · rw [threeState_sum,threeStateBoxRay,threeStateRow_zero,threeStateRow_one,threeStateRow_two]
    field_simp

def threeStateQuadrilateral (b B : ℝ) : Set (Fin 3→ℝ) :=
  {x | x∈finitePosteriorSet (Fin 3) ∧
    x 1≤x 0 ∧ x 0≤b*x 1 ∧ x 2≤x 1/B}

theorem threeStateBoxRay_mem (b B r s : ℝ) (_hB : 0<B)
    (hr : 1≤r) (hr' : r≤b) (hs : 0≤s) (hs' : s≤1/B) :
    threeStateBoxRay r s∈threeStateQuadrilateral b B := by
  have hr₀ : 0≤r := zero_le_one.trans hr
  have hd : 0<r+1+s := by linarith
  refine ⟨threeStateBoxRay_probability r s hr₀ hs,?_ ,?_ ,?_⟩
  · exact (div_le_div_iff_of_pos_right hd).mpr hr
  · change r/(r+1+s)≤b*(1/(r+1+s))
    rw [mul_one_div]
    exact (div_le_div_iff_of_pos_right hd).mpr hr'
  · change s/(r+1+s)≤1/(r+1+s)/B
    rw [div_right_comm]
    exact (div_le_div_iff_of_pos_right hd).mpr hs'

theorem threeStateQuadrilateral_corner_extreme (b B r s : ℝ)
    (hb : 1<b) (hB : 0<B) (hr : r=1 ∨ r=b) (hs : s=0 ∨ s=1/B) :
    threeStateBoxRay r s∈(threeStateQuadrilateral b B).extremePoints ℝ := by
  have hr₀ : 1≤r := hr.elim (fun h=>h.symm.le) (fun h=>h.symm ▸ hb.le)
  have hr₁ : r≤b := hr.elim (fun h=>h.symm ▸ hb.le) (fun h=>h.le)
  have hs₀ : 0≤s := hs.elim (fun h=>h.symm.le) (fun h=>h.symm ▸ by positivity)
  have hs₁ : s≤1/B := hs.elim (fun h=>h.symm ▸ by positivity) (fun h=>h.le)
  have hv := threeStateBoxRay_mem b B r s hB hr₀ hr₁ hs₀ hs₁
  apply mem_extremePoints_iff_left.mpr
  refine ⟨hv,fun y hy z hz hseg=>?_⟩
  obtain ⟨u,w,hu,hw,hum,hEq⟩ := hseg
  have hl₀ : y 0=r*y 1 := by
    have h0 := congrFun hEq (0:Fin 3)
    have h1 := congrFun hEq (1:Fin 3)
    change u*y 0+w*z 0=r/(r+1+s) at h0
    change u*y 1+w*z 1=1/(r+1+s) at h1
    have he : u*(y 0-r*y 1)+w*(z 0-r*z 1)=0 := by
      calc
        _=(u*y 0+w*z 0)-r*(u*y 1+w*z 1) := by ring
        _=0 := by rw [h0,h1,mul_one_div,sub_self]
    rcases hr with rfl|rfl
    · have hy' : 0≤y 0-1*y 1 := by simpa using sub_nonneg.mpr hy.2.1
      have hz' : 0≤z 0-1*z 1 := by simpa using sub_nonneg.mpr hz.2.1
      have h0' : u*(y 0-1*y 1)=0 := le_antisymm (by linarith [mul_nonneg hw.le hz']) (mul_nonneg hu.le hy')
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left hu.ne')
    · have hy' : y 0-r*y 1≤0 := sub_nonpos.mpr hy.2.2.1
      have hz' : z 0-r*z 1≤0 := sub_nonpos.mpr hz.2.2.1
      have h0' : u*(y 0-r*y 1)=0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hu.le hy')
        (by linarith [mul_nonpos_of_nonneg_of_nonpos hw.le hz'])
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left hu.ne')
  have hl₂ : y 2=s*y 1 := by
    have h2 := congrFun hEq (2:Fin 3)
    have h1 := congrFun hEq (1:Fin 3)
    change u*y 2+w*z 2=s/(r+1+s) at h2
    change u*y 1+w*z 1=1/(r+1+s) at h1
    have he : u*(y 2-s*y 1)+w*(z 2-s*z 1)=0 := by
      calc
        _=(u*y 2+w*z 2)-s*(u*y 1+w*z 1) := by ring
        _=0 := by rw [h2,h1,mul_one_div,sub_self]
    rcases hs with rfl|rfl
    · have hy' : 0≤y 2-0*y 1 := by simpa using hy.1.1 (2:Fin 3)
      have hz' : 0≤z 2-0*z 1 := by simpa using hz.1.1 (2:Fin 3)
      have h0' : u*(y 2-0*y 1)=0 := le_antisymm (by linarith [mul_nonneg hw.le hz']) (mul_nonneg hu.le hy')
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left hu.ne')
    · have hy' : y 2-1/B*y 1≤0 := sub_nonpos.mpr (by simpa [div_eq_mul_inv,mul_comm] using hy.2.2.2)
      have hz' : z 2-1/B*z 1≤0 := sub_nonpos.mpr (by simpa [div_eq_mul_inv,mul_comm] using hz.2.2.2)
      have h0' : u*(y 2-1/B*y 1)=0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hu.le hy')
        (by linarith [mul_nonpos_of_nonneg_of_nonpos hw.le hz'])
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left hu.ne')
  have h1 := hy.1.2
  rw [threeState_sum,hl₀,hl₂] at h1
  have hp : 0<r+1+s := by linarith
  have hcenter : y 1=1/(r+1+s) := (eq_div_iff hp.ne').mpr (calc
    y 1*(r+1+s)=r*y 1+y 1+s*y 1 := by ring
    _=1 := h1)
  funext i
  fin_cases i
  · change y 0=r/(r+1+s)
    rw [hl₀,hcenter,mul_one_div]
  · exact hcenter
  · change y 2=s/(r+1+s)
    rw [hl₂,hcenter,mul_one_div]

#print axioms threeStateQuadrilateral_corner_extreme
end ThreeStateQuadrilateral
section ThreeStateOddsPanel
local notation "Δ₃" => FinitePosteriorSimplex (Fin 3)

def oddsFiniteTest (a : ℝ) (i j : Fin 3) : FinitePosteriorMenu (Fin 3) :=
  ⟨1,Fin.cases (fun t=>if t=i then 1 else 0) (fun _ t=>if t=j then a else 0)⟩

theorem oddsFiniteTest_first (a : ℝ) (i j : Fin 3) (x : Fin 3→ℝ) :
    posteriorDot ((oddsFiniteTest a i j).payoff 0) x=x i := by
  classical
  change posteriorDot (fun t=>if t=i then 1 else 0) x=x i
  simp [posteriorDot_apply,Finset.sum_ite_eq']

theorem oddsFiniteTest_second (a : ℝ) (i j : Fin 3) (x : Fin 3→ℝ) :
    posteriorDot ((oddsFiniteTest a i j).payoff 1) x=a*x j := by
  classical
  change posteriorDot (fun t=>if t=j then a else 0) x=a*x j
  simp [posteriorDot_apply,Finset.sum_ite_eq']

abbrev oddsToken (A : Finset ℝ) := (↑A) × Fin 3 × Fin 3

def oddsPanel (A : Finset ℝ) : Fin (Fintype.card (oddsToken A))→FinitePosteriorMenu (Fin 3) :=
  fun l=>let o := (Fintype.equivFin (oddsToken A)).symm l
         oddsFiniteTest o.1.val o.2.1 o.2.2

def stableOdds (x y : Fin 3→ℝ) (a : ℝ) (i j : Fin 3) : Prop :=
   (a*x j≤x i→a*y j≤y i)∧(x i≤a*x j→y i≤a*y j)

theorem stableOdds_swap (x y : Fin 3→ℝ) {a : ℝ} (ha : 0<a) (i j : Fin 3) :
    stableOdds x y a i j ↔ stableOdds x y a⁻¹ j i := by
  unfold stableOdds
  have h (v : Fin 3→ℝ) : a⁻¹*v i≤v j ↔ v i≤a*v j := by
    rw [← div_eq_inv_mul,div_le_iff₀ ha,mul_comm]
  have h' (v : Fin 3→ℝ) : v j≤a⁻¹*v i ↔ a*v j≤v i := by
    rw [← div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
  rw [h x,h y,h' x,h' y,and_comm]

theorem oddsMenuCell_actual (A : Finset ℝ) (x : Δ₃) (y : Fin 3→ℝ) :
    y∈preservingMenuCell (oddsPanel A) x ↔
      y∈finitePosteriorSet (Fin 3) ∧ (∀ i,x.val i=0→y i=0) ∧
      ∀ a∈A,∀ i j,stableOdds x.val y a i j := by
  let Good (menu : FinitePosteriorMenu (Fin 3)) : Prop :=
    ∀ u : MenuAction menu,
      (∀ v : MenuAction menu,posteriorDot (menu.payoff v) x.val≤posteriorDot (menu.payoff u) x.val)→
        (∀ v : MenuAction menu,posteriorDot (menu.payoff v) y≤posteriorDot (menu.payoff u) y)
  have hPair (a : ℝ) (i j : Fin 3) : Good (oddsFiniteTest a i j) ↔ stableOdds x.val y a i j := by
    dsimp [Good]
    refine ⟨fun h=>⟨?_,?_⟩,fun h u hu v=>?_⟩
    · intro hp
      have h0 : ∀ v : Fin 2,posteriorDot ((oddsFiniteTest a i j).payoff v) x.val≤
          posteriorDot ((oddsFiniteTest a i j).payoff 0) x.val := by
        intro v
        fin_cases v
        · exact le_rfl
        · change posteriorDot ((oddsFiniteTest a i j).payoff 1) x.val≤
            posteriorDot ((oddsFiniteTest a i j).payoff 0) x.val
          simpa only [oddsFiniteTest_first,oddsFiniteTest_second] using hp
      simpa only [oddsFiniteTest_first,oddsFiniteTest_second] using h 0 h0 1
    · intro hp
      have h1 : ∀ v : Fin 2,posteriorDot ((oddsFiniteTest a i j).payoff v) x.val≤
          posteriorDot ((oddsFiniteTest a i j).payoff 1) x.val := by
        intro v
        fin_cases v
        · change posteriorDot ((oddsFiniteTest a i j).payoff 0) x.val≤
            posteriorDot ((oddsFiniteTest a i j).payoff 1) x.val
          simpa only [oddsFiniteTest_first,oddsFiniteTest_second] using hp
        · exact le_rfl
      simpa only [oddsFiniteTest_first,oddsFiniteTest_second] using h 1 h1 0
    · fin_cases u <;> fin_cases v
      · exact le_rfl
      · change posteriorDot ((oddsFiniteTest a i j).payoff 1) y≤
          posteriorDot ((oddsFiniteTest a i j).payoff 0) y
        have ht := hu 1
        change posteriorDot ((oddsFiniteTest a i j).payoff 1) x.val≤
          posteriorDot ((oddsFiniteTest a i j).payoff 0) x.val at ht
        simp only [oddsFiniteTest_first,oddsFiniteTest_second] at ht ⊢
        exact h.1 ht
      · change posteriorDot ((oddsFiniteTest a i j).payoff 0) y≤
          posteriorDot ((oddsFiniteTest a i j).payoff 1) y
        have ht := hu 0
        change posteriorDot ((oddsFiniteTest a i j).payoff 0) x.val≤
          posteriorDot ((oddsFiniteTest a i j).payoff 1) x.val at ht
        simp only [oddsFiniteTest_first,oddsFiniteTest_second] at ht ⊢
        exact h.2 ht
      · exact le_rfl
  constructor
  · rintro ⟨hy,hz,ho⟩
    refine ⟨hy,hz,fun a ha i j=>?_⟩
    let z : oddsToken A := (⟨a,ha⟩,i,j)
    let l := (Fintype.equivFin (oddsToken A)) z
    have he : oddsPanel A l=oddsFiniteTest a i j := by
      unfold oddsPanel l
      rw [Equiv.symm_apply_apply]
    apply (hPair a i j).mp
    rw [← he]
    exact ho l
  · rintro ⟨hy,hz,ho⟩
    refine ⟨hy,hz,fun l=>?_⟩
    let z := (Fintype.equivFin (oddsToken A)).symm l
    exact (hPair z.1.val z.2.1 z.2.2).mpr (ho _ z.1.property _ _)

end ThreeStateOddsPanel

section ThreeStateOddsCell
local notation "Δ₃" => FinitePosteriorSimplex (Fin 3)

theorem stableOdds_of_order_preservation (x y : Fin 3→ℝ) (a : ℝ) (i j : Fin 3)
    (h : a*x j<x i ∧ a*y j≤y i ∨ x i<a*x j ∧ y i≤a*y j) :
    stableOdds x y a i j := by
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact ⟨fun _=>hy,fun h=>(hx.not_ge h).elim⟩
  · exact ⟨fun h=>(hx.not_ge h).elim,fun _=>hy⟩

theorem oddsPanel_is_literal_quadrilateral
    (A : Finset ℝ) (b B : ℝ) (hApos : ∀ a∈A,0<a)
    (hInv : ∀ a∈A,a⁻¹∈A) (hone : 1∈A) (hb : b∈A) (hB : B∈A)
    (hGap : ∀ a∈A,a≤1∨b≤a) (hUpper : ∀ a∈A,a≤B)
    (x : Δ₃) (hX : ∀ i,0<x.val i)
    (h01 : x.val 1<x.val 0) (h01' : x.val 0<b*x.val 1)
    (h12 : B*x.val 2<x.val 1) :
    preservingMenuCell (oddsPanel A) x=threeStateQuadrilateral b B := by
  have hBpos := hApos B hB
  ext y
  rw [oddsMenuCell_actual]
  constructor
  · rintro ⟨hy,_,hc⟩
    refine ⟨hy,?_,?_,?_⟩
    · simpa only [one_mul] using (hc 1 hone 0 1).1 (by simpa only [one_mul] using h01.le)
    · exact (hc b hb 0 1).2 h01'.le
    · exact (le_div_iff₀ hBpos).mpr (by
        simpa only [mul_comm] using (hc B hB 1 2).1 h12.le)
  · rintro ⟨hy,y01,y01',y12⟩
    refine ⟨hy,fun i hi=>(ne_of_gt (hX i) hi).elim,fun a ha i j=>?_⟩
    have hForward01 (a : ℝ) (ha : a∈A) : stableOdds x.val y a 0 1 := by
      apply stableOdds_of_order_preservation
      rcases hGap a ha with h|h
      · left
        exact ⟨((by simpa using mul_le_mul_of_nonneg_right h (hX 1).le : a*x.val 1≤x.val 1).trans_lt h01),
          ((by simpa using mul_le_mul_of_nonneg_right h (hy.1 1) : a*y 1≤y 1).trans y01)⟩
      · right
        exact ⟨h01'.trans_le (mul_le_mul_of_nonneg_right h (hX 1).le),
          y01'.trans (mul_le_mul_of_nonneg_right h (hy.1 1))⟩
    have hToTwo (i : Fin 3) (hix : x.val 1≤x.val i) (hiy : y 1≤y i)
        (a : ℝ) (ha : a∈A) : stableOdds x.val y a i 2 := by
      apply stableOdds_of_order_preservation
      left
      exact ⟨((mul_le_mul_of_nonneg_right (hUpper a ha) (hX 2).le).trans_lt h12).trans_le hix,
        ((mul_le_mul_of_nonneg_right (hUpper a ha) (hy.1 2)).trans
          (by simpa only [mul_comm] using (le_div_iff₀ hBpos).mp y12)).trans hiy⟩
    have hDiag (i : Fin 3) : stableOdds x.val y a i i := by
      refine ⟨fun hh=>?_,fun hh=>?_⟩
      · have h := le_of_mul_le_mul_right (show a*x.val i≤1*x.val i by simpa using hh) (hX i)
        simpa using mul_le_mul_of_nonneg_right h (hy.1 i)
      · have h := le_of_mul_le_mul_right (show 1*x.val i≤a*x.val i by simpa using hh) (hX i)
        simpa using mul_le_mul_of_nonneg_right h (hy.1 i)
    fin_cases i <;> fin_cases j
    · exact hDiag 0
    · exact hForward01 a ha
    · exact hToTwo 0 h01.le y01 a ha
    · exact (stableOdds_swap x.val y (hApos _ ha) 1 0).mpr (hForward01 _ (hInv a ha))
    · exact hDiag 1
    · exact hToTwo 1 le_rfl le_rfl a ha
    · exact (stableOdds_swap x.val y (hApos _ ha) 2 0).mpr (hToTwo 0 h01.le y01 _ (hInv a ha))
    · exact (stableOdds_swap x.val y (hApos _ ha) 2 1).mpr (hToTwo 1 le_rfl le_rfl _ (hInv a ha))
    · exact hDiag 2

theorem normalizedQuadCenter_strict (b B : ℝ) (hb : 1<b) (hB : 1<B) :
    ∃ x : Δ₃, (∀ i,0<x.val i) ∧ x.val 1<x.val 0 ∧
      x.val 0<b*x.val 1 ∧ B*x.val 2<x.val 1 := by
  let r := (1+b)/2
  let s := 1/(2*B)
  have hr : 1<r := by dsimp [r]; linarith
  have hr' : r<b := by dsimp [r]; linarith
  have hB' : 0<B := zero_lt_one.trans hB
  have hs : 0<s := by dsimp [s]; positivity
  let x : Δ₃ := ⟨threeStateBoxRay r s,threeStateBoxRay_probability r s (zero_le_one.trans hr.le) hs.le⟩
  have hd : 0<r+1+s := by linarith
  refine ⟨x,fun i=>?_,?_,?_,?_⟩
  · fin_cases i
    · exact div_pos (zero_lt_one.trans hr) hd
    · exact div_pos zero_lt_one hd
    · exact div_pos hs hd
  · exact (div_lt_div_iff_of_pos_right hd).mpr hr
  · change r/(r+1+s)<b*(1/(r+1+s))
    rw [mul_one_div]
    exact (div_lt_div_iff_of_pos_right hd).mpr hr'
  · change B*(s/(r+1+s))<1/(r+1+s)
    rw [mul_div_assoc']
    apply (div_lt_div_iff_of_pos_right hd).mpr
    dsimp [s]
    rw [mul_one_div,div_lt_one (by positivity)]
    linarith

#print axioms oddsPanel_is_literal_quadrilateral
end ThreeStateOddsCell

section ThreeStateNonSimplex
local notation "Δ₃" => FinitePosteriorSimplex (Fin 3)

theorem threeStateBoxRay_param_injective {r s r' s' : ℝ}
    (hr : 0≤r) (hs : 0≤s) (hr' : 0≤r') (hs' : 0≤s')
    (h : threeStateBoxRay r s=threeStateBoxRay r' s') : r=r' ∧ s=s' := by
  have hD : 0<r+1+s := by linarith
  have hD' : 0<r'+1+s' := by linarith
  have he := congrFun h (1:Fin 3)
  change 1/(r+1+s)=1/(r'+1+s') at he
  have hSum : r+1+s=r'+1+s' := by simpa [one_div] using he
  have h0 := congrFun h (0:Fin 3)
  have h2 := congrFun h (2:Fin 3)
  change r/(r+1+s)=r'/(r'+1+s') at h0
  change s/(r+1+s)=s'/(r'+1+s') at h2
  rw [← hSum] at h0 h2
  exact ⟨(div_left_inj' hD.ne').mp h0,(div_left_inj' hD.ne').mp h2⟩

def threeStateCornerParams (b B : ℝ) (t : Bool×Bool) : ℝ×ℝ :=
  ((if t.1 then b else 1),(if t.2 then 1/B else 0))

theorem threeStateQuadrilateral_not_affineIndependent (b B : ℝ) (hb : 1<b) (hB : 0<B) :
    ¬AffineIndependent ℝ
      (Subtype.val : ((threeStateQuadrilateral b B).extremePoints ℝ)→Fin 3→ℝ) := by
  classical
  let r (t : Bool×Bool) := (threeStateCornerParams b B t).1
  let s (t : Bool×Bool) := (threeStateCornerParams b B t).2
  have hr (t : Bool×Bool) : r t=1∨r t=b := by rcases t with ⟨(_|_),_⟩ <;> simp [r,threeStateCornerParams]
  have hs (t : Bool×Bool) : s t=0∨s t=1/B := by rcases t with ⟨_,(_|_)⟩ <;> simp [s,threeStateCornerParams]
  have hr₀ (t : Bool×Bool) : 0≤r t := (hr t).elim (fun he=>he.symm ▸ zero_le_one)
    (fun he=>he.symm ▸ (zero_le_one.trans hb.le))
  have hs₀ (t : Bool×Bool) : 0≤s t := (hs t).elim (fun he=>he.symm.le)
    (fun he=>he.symm ▸ (one_div_nonneg.mpr hB.le))
  let f (t : Bool×Bool) : (threeStateQuadrilateral b B).extremePoints ℝ :=
    ⟨threeStateBoxRay (r t) (s t),threeStateQuadrilateral_corner_extreme b B _ _ hb hB (hr t) (hs t)⟩
  have hf : Injective f := by
    intro t t' he
    obtain ⟨h₁,h₂⟩ := threeStateBoxRay_param_injective (hr₀ t) (hs₀ t) (hr₀ t') (hs₀ t')
      (congrArg Subtype.val he)
    have hd : (0:ℝ)<1/B := one_div_pos.mpr hB
    apply Prod.ext
    · change (if t.1 then b else 1)=(if t'.1 then b else 1) at h₁
      cases h : t.1 <;> cases h' : t'.1 <;> simp [h,h'] at h₁ ⊢ <;> linarith
    · change (if t.2 then 1/B else 0)=(if t'.2 then 1/B else 0) at h₂
      cases h : t.2 <;> cases h' : t'.2 <;> simp [h,h'] at h₂ ⊢ <;> linarith
  intro h
  have hI : AffineIndependent ℝ (fun t=>threeStateBoxRay (r t) (s t)) := h.comp_embedding ⟨f,hf⟩
  let coef (t : Bool×Bool) : ℝ := (if t.1=t.2 then 1 else -1)*(r t+1+s t)
  have hcoef : ∑ t,coef t=0 := by
    simp only [coef,r,s,threeStateCornerParams,Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    ring
  have hcomb : ∑ t,coef t • threeStateBoxRay (r t) (s t)=0 := by
    have term (t : Bool×Bool) :
        coef t • threeStateBoxRay (r t) (s t)=
          (if t.1=t.2 then (1:ℝ) else -1) • threeStateRow (r t) 1 (s t) := by
      have hd : r t+1+s t≠0 := by linarith [hr₀ t,hs₀ t]
      funext i
      fin_cases i
      · change ((if t.1=t.2 then (1:ℝ) else -1)*(r t+1+s t))*(r t/(r t+1+s t))=_
        change _=(if t.1=t.2 then (1:ℝ) else -1)*r t
        field_simp
      · change ((if t.1=t.2 then (1:ℝ) else -1)*(r t+1+s t))*(1/(r t+1+s t))=_
        change _=(if t.1=t.2 then (1:ℝ) else -1)*1
        field_simp
      · change ((if t.1=t.2 then (1:ℝ) else -1)*(r t+1+s t))*(s t/(r t+1+s t))=_
        change _=(if t.1=t.2 then (1:ℝ) else -1)*s t
        field_simp
    simp_rw [term]
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Fintype.sum_prod_type,
      Fintype.sum_bool,r,s,threeStateCornerParams,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    let G (i : Fin 3) : ℝ := 1*threeStateRow b 1 (1/B) i+(-1)*threeStateRow b 1 0 i+
      ((-1)*threeStateRow 1 1 (1/B) i+1*threeStateRow 1 1 0 i)
    change G i=0
    have G₀ : G 0=0 := by simp [G,threeStateRow_zero]
    have G₁ : G 1=0 := by simp [G,threeStateRow_one]
    have G₂ : G 2=0 := by simp [G,threeStateRow_two]
    fin_cases i
    · exact G₀
    · exact G₁
    · exact G₂
  rw [affineIndependent_iff_of_fintype] at hI
  have H := hI coef hcoef
  rw [Finset.weightedVSub_eq_linear_combination _ hcoef] at H
  have h0 := H hcomb (false,false)
  norm_num [coef,r,s,threeStateCornerParams] at h0

theorem oddsPanel_quadrilateral_not_simplex (A : Finset ℝ) (b B : ℝ)
    (hb : 1<b) (hB : 0<B) (x : Δ₃)
    (h : preservingMenuCell (oddsPanel A) x=threeStateQuadrilateral b B) :
    ¬posteriorCellIsSimplex (oddsPanel A) x := by
  rw [posteriorCell_simplex_is_actual_vertices,h]
  exact threeStateQuadrilateral_not_affineIndependent b B hb hB

#print axioms threeStateQuadrilateral_not_affineIndependent
end ThreeStateNonSimplex

section ThreeStatePaidExperiment
local notation "Δ₃" => FinitePosteriorSimplex (Fin 3)

def uniformThreeStatePrior : FullFiniteDecisionPrior (Fin 3) :=
  ⟨fun _=>1/3,fun _=>by norm_num,by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num⟩

def threeStateCompanion (x : Δ₃) : Δ₃ :=
  ⟨fun i=>(1/3-x.val i/4)/(3/4),⟨fun i=>by
    have h := posteriorCoordinate_le_one i x
    exact div_nonneg (by unfold posteriorCoordinate at h; linarith) (by norm_num),by
    rw [threeState_sum]
    have h := x.property.2
    rw [threeState_sum] at h
    linarith⟩⟩

def threeStateTwoReadout (x : Δ₃) : Fin 2→Δ₃ :=
  Fin.cases x (fun _=>threeStateCompanion x)

def threeStateTwoMix : Measure (Fin 2) :=
  ENNReal.ofReal (1/4) • Measure.dirac 0+ENNReal.ofReal (3/4) • Measure.dirac 1

instance threeStateTwoMix_probability : IsProbabilityMeasure threeStateTwoMix := ⟨by
  rw [threeStateTwoMix,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    measure_univ,measure_univ,mul_one,mul_one,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem threeStateTwoReadout_measurable (x : Δ₃) : Measurable (threeStateTwoReadout x) :=
  measurable_of_countable _

def threeStateTwoRows (x : Δ₃) (i : Fin 3) : Measure (Fin 2) :=
  ((uniformThreeStatePrior.weight i:ℝ≥0∞)⁻¹) •
    threeStateTwoMix.withDensity (posteriorCoordWeight i ∘ threeStateTwoReadout x)

theorem threeStateTwoWeighted (x : Δ₃) (i : Fin 3) :
    (∫⁻ j,posteriorCoordWeight i (threeStateTwoReadout x j) ∂threeStateTwoMix) =
      (uniformThreeStatePrior.weight i:ℝ≥0∞) := by
  rw [threeStateTwoMix,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure]
  simp only [smul_eq_mul,lintegral_dirac]
  change ENNReal.ofReal (1/4)*ENNReal.ofReal (x.val i)+
    ENNReal.ofReal (3/4)*ENNReal.ofReal ((1/3-x.val i/4)/(3/4))=_
  rw [← ENNReal.ofReal_mul (by norm_num : 0≤(1/4:ℝ)),
    ← ENNReal.ofReal_mul (by norm_num : 0≤(3/4:ℝ)),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (x.property.1 i))
      (mul_nonneg (by norm_num) (show 0≤(1/3-x.val i/4)/(3/4) from (threeStateCompanion x).property.1 i))]
  have h : (1/4:ℝ)*x.val i+(3/4)*((1/3-x.val i/4)/(3/4))=1/3 := by ring
  rw [h]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<3)]
  norm_num [uniformThreeStatePrior]

theorem threeStateTwoRows_weighted (x : Δ₃) (i : Fin 3) :
    (uniformThreeStatePrior.weight i:ℝ≥0∞) • threeStateTwoRows x i=
      threeStateTwoMix.withDensity (posteriorCoordWeight i ∘ threeStateTwoReadout x) := by
  rw [threeStateTwoRows,smul_smul,ENNReal.mul_inv_cancel
    (by simp [uniformThreeStatePrior]) (by simp),one_smul]

instance threeStateTwoRows_probability (x : Δ₃) (i : Fin 3) :
    IsProbabilityMeasure (threeStateTwoRows x i) := ⟨by
  rw [threeStateTwoRows,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp only [Function.comp_apply]
  rw [threeStateTwoWeighted,ENNReal.inv_mul_cancel (by simp [uniformThreeStatePrior]) (by simp)]⟩

theorem threeStateTwoRows_reference (x : Δ₃) :
    posteriorReference uniformThreeStatePrior (threeStateTwoRows x)=threeStateTwoMix := by
  ext1 E hE
  rw [posteriorReference,Measure.finsetSum_apply]
  simp_rw [threeStateTwoRows_weighted,withDensity_apply _ hE,Function.comp_apply]
  rw [← lintegral_finsetSum]
  · trans ∫⁻ _ in E,(1:ℝ≥0∞) ∂threeStateTwoMix
    · apply lintegral_congr
      intro t
      simp only [posteriorCoordWeight,← ENNReal.ofReal_sum_of_nonneg (fun j _=>(threeStateTwoReadout x t).property.1 j),
        (threeStateTwoReadout x t).property.2,ENNReal.ofReal_one]
    · rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  · exact fun i _=>(posteriorCoordWeight_measurable i).comp (threeStateTwoReadout_measurable x)

theorem threeStateTwoRows_exactPosterior (x : Δ₃) :
    finitePosteriorLaw uniformThreeStatePrior (threeStateTwoRows x)=
      ENNReal.ofReal (1/4) • Measure.dirac x+
        ENNReal.ofReal (3/4) • Measure.dirac (threeStateCompanion x) := by
  let π := uniformThreeStatePrior
  let P := threeStateTwoRows x
  have hAE (i : Fin 3) : (posteriorCoordWeight i∘finitePosteriorReadout π P)=ᵐ[threeStateTwoMix]
      posteriorCoordWeight i∘threeStateTwoReadout x := by
    have hw := finitePosteriorReadout_weighted_density π P i
    rw [threeStateTwoRows_reference x,threeStateTwoRows_weighted x i] at hw
    have e : threeStateTwoMix.withDensity (posteriorCoordWeight i∘finitePosteriorReadout π P)=
       threeStateTwoMix.withDensity (posteriorCoordWeight i∘threeStateTwoReadout x) := hw
    have h := Measure.rnDeriv_withDensity threeStateTwoMix
      ((posteriorCoordWeight_measurable i).comp (finitePosteriorReadout_measurable π P))
    rw [e] at h
    exact h.symm.trans (Measure.rnDeriv_withDensity threeStateTwoMix
      ((posteriorCoordWeight_measurable i).comp (threeStateTwoReadout_measurable x)))
  have hEq : finitePosteriorReadout π P=ᵐ[threeStateTwoMix] threeStateTwoReadout x := by
    filter_upwards [ae_all_iff.mpr hAE] with t ht
    apply Subtype.ext
    funext i
    exact (ENNReal.ofReal_eq_ofReal_iff ((finitePosteriorReadout π P t).property.1 i)
      ((threeStateTwoReadout x t).property.1 i)).mp (ht i)
  rw [finitePosteriorLaw,threeStateTwoRows_reference,Measure.map_congr hEq,threeStateTwoMix,
    Measure.map_add _ _ (threeStateTwoReadout_measurable x),
    Measure.map_smul _ (threeStateTwoReadout_measurable x).aemeasurable,
    Measure.map_smul _ (threeStateTwoReadout_measurable x).aemeasurable,Measure.map_dirac,
    Measure.map_dirac]
  all_goals rfl

#print axioms threeStateTwoRows_exactPosterior
end ThreeStatePaidExperiment

section ThreeStateOddsClosure
local notation "Δ₃" => FinitePosteriorSimplex (Fin 3)

def oddsInverseClosure (A : Finset ℝ) : Finset ℝ := A ∪ A.image (fun a=>a⁻¹)

theorem oddsInverseClosure_pos (A : Finset ℝ) (h : ∀ a∈A,0<a)
    (a : ℝ) (ha : a∈oddsInverseClosure A) : 0<a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact h a ha
  · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact inv_pos.mpr (h d hd)

theorem oddsInverseClosure_one (A : Finset ℝ) (h : 1∈A) :
    1∈oddsInverseClosure A := Finset.mem_union.mpr (Or.inl h)

theorem oddsInverseClosure_closed (A : Finset ℝ) (a : ℝ) (ha : a∈oddsInverseClosure A) :
    a⁻¹∈oddsInverseClosure A := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ ha))
  · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_union.mpr (Or.inl (by simpa using hd))

theorem oddsInverseClosure_has_above_one (A : Finset ℝ)
    (h : ∀ a∈A,0<a) (hn : ∃ a∈A,a≠1) :
    ∃ a∈oddsInverseClosure A,1<a := by
  obtain ⟨a,ha,hq⟩ := hn
  rcases lt_or_gt_of_ne hq with hl|hu
  · refine ⟨a⁻¹,Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ ha)),?_⟩
    rw [← one_div,lt_div_iff₀ (h a ha),one_mul]
    exact hl
  · exact ⟨a,Finset.mem_union.mpr (Or.inl ha),hu⟩

theorem oddsClosure_bounds (A : Finset ℝ) (h : ∃ a∈A,1<a) :
    ∃ b∈A,∃ B∈A, 1<b ∧ 1<B ∧ (∀ a∈A,a≤1∨b≤a) ∧ (∀ a∈A,a≤B) := by
  obtain ⟨a,ha,hpos⟩ := h
  let F := A.filter (fun a=>1<a)
  have hF : F.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hpos⟩⟩
  have hA : A.Nonempty := ⟨a,ha⟩
  let b := F.min' hF
  let B := A.max' hA
  have hb := Finset.mem_filter.mp (F.min'_mem hF)
  refine ⟨b,hb.1,B,A.max'_mem hA,hb.2,hpos.trans_le (A.le_max' _ ha),fun d hd=>?_,fun d hd=>A.le_max' _ hd⟩
  by_cases he : 1<d
  · exact Or.inr (F.min'_le d (Finset.mem_filter.mpr ⟨hd,he⟩))
  · exact Or.inl (le_of_not_gt he)

theorem oddsMenuValue_exact (a : ℝ) (i j : Fin 3) (x : Δ₃) :
    posteriorMenuValue (oddsFiniteTest a i j) x=max (x.val i) (a*x.val j) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro u _
    fin_cases u
    · change posteriorDot ((oddsFiniteTest a i j).payoff 0) x.val≤_
      rw [oddsFiniteTest_first]
      exact le_max_left _ _
    · change posteriorDot ((oddsFiniteTest a i j).payoff 1) x.val≤_
      rw [oddsFiniteTest_second]
      exact le_max_right _ _
  · apply max_le
    · rw [← oddsFiniteTest_first a i j x.val]
      exact posteriorMenuValue_payoff_le _ _ 0
    · rw [← oddsFiniteTest_second a i j x.val]
      exact posteriorMenuValue_payoff_le _ _ 1

theorem oddsMenuValue_inverse {a : ℝ} (ha : 0<a) (i j : Fin 3) (x : Δ₃) :
    posteriorMenuValue (oddsFiniteTest a⁻¹ i j) x=
      a⁻¹*posteriorMenuValue (oddsFiniteTest a j i) x := by
  rw [oddsMenuValue_exact,oddsMenuValue_exact,mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le)]
  rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul,max_comm]

theorem oddsPanel_scores_eq (A : Finset ℝ) (a b : ProbabilityMeasure Δ₃) :
    (∀ l,posteriorDecisionScore (oddsPanel A l) a=posteriorDecisionScore (oddsPanel A l) b) ↔
      ∀ t∈A,∀ i j,posteriorDecisionScore (oddsFiniteTest t i j) a=
        posteriorDecisionScore (oddsFiniteTest t i j) b := by
  constructor
  · intro h t ht i j
    let z : oddsToken A := (⟨t,ht⟩,i,j)
    have he : oddsPanel A ((Fintype.equivFin (oddsToken A)) z)=oddsFiniteTest t i j := by
      unfold oddsPanel
      rw [Equiv.symm_apply_apply]
    rw [← he]
    exact h _
  · intro h l
    let z := (Fintype.equivFin (oddsToken A)).symm l
    exact h _ z.1.property _ _

theorem oddsInverseClosure_preservation_iff (A : Finset ℝ) (hA : ∀ t∈A,0<t)
    (π : FullFiniteDecisionPrior (Fin 3)) (a b : ProbabilityMeasure Δ₃) :
    preservesPosteriorMenus (oddsPanel (oddsInverseClosure A)) π a b ↔
      preservesPosteriorMenus (oddsPanel A) π a b := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [oddsPanel_scores_eq,oddsPanel_scores_eq]
  apply and_congr_right
  intro _
  constructor
  · exact fun h t ht i j=>h t (Finset.mem_union.mpr (Or.inl ht)) i j
  · intro h t ht i j
    rcases Finset.mem_union.mp ht with ht|ht
    · exact h t ht i j
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
      have he := h d hd j i
      unfold posteriorDecisionScore at he ⊢
      simp_rw [oddsMenuValue_inverse (hA d hd)]
      rw [integral_const_mul,integral_const_mul,he]

#print axioms oddsInverseClosure_preservation_iff
end ThreeStateOddsClosure

section PrintedThreeStateOdds
local notation "Δ₃" => FinitePosteriorSimplex (Fin 3)

theorem threeStateTwoPosterior_has_atom (x : Δ₃) :
    (printedOriginalPosterior uniformThreeStatePrior (threeStateTwoRows x) : Measure Δ₃) {x}≠0 := by
  change finitePosteriorLaw uniformThreeStatePrior (threeStateTwoRows x) {x}≠0
  rw [threeStateTwoRows_exactPosterior,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_singleton _),mul_one]
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) le_self_add)

theorem printed_three_states_two_outcomes_no_greatest
    (A : Finset ℝ) (hpos : ∀ a∈A,0<a) (hone : 1∈A) (hother : ∃ a∈A,a≠1) :
    ∃ P : Fin 3→Measure (Fin 2), ∃ hP : ∀ i,IsProbabilityMeasure (P i),
      letI := hP
      ¬∃ b, posteriorDecisionGreatest (oddsPanel A) uniformThreeStatePrior
        (printedOriginalPosterior uniformThreeStatePrior P) b := by
  let F := oddsInverseClosure A
  have hFpos (t : ℝ) (ht : t∈F) := oddsInverseClosure_pos A hpos t ht
  obtain ⟨s,hs,B,hB,hs₀,hB₀,hgap,hU⟩ := oddsClosure_bounds F (oddsInverseClosure_has_above_one A hpos hother)
  obtain ⟨x,hx,h01,h01',h12⟩ := normalizedQuadCenter_strict s B hs₀ hB₀
  have hCell := oddsPanel_is_literal_quadrilateral F s B hFpos
    (oddsInverseClosure_closed A) (oddsInverseClosure_one A hone) hs hB hgap hU x hx h01 h01' h12
  have hNon := oddsPanel_quadrilateral_not_simplex F s B hs₀ (hFpos B hB) x hCell
  let P := threeStateTwoRows x
  let a := printedOriginalPosterior uniformThreeStatePrior P
  refine ⟨P,fun i=>threeStateTwoRows_probability x i,?_⟩
  rintro ⟨b,hb⟩
  have hTest (c : ProbabilityMeasure Δ₃) :=
    oddsInverseClosure_preservation_iff A hpos uniformThreeStatePrior a c
  have hGreat : posteriorDecisionGreatest (oddsPanel F) uniformThreeStatePrior a b :=
    ⟨(hTest b).mpr hb.1,fun c hc=>hb.2 c ((hTest c).mp hc)⟩
  have hAe := (posteriorGreatest_iff_simplex (oddsPanel F) uniformThreeStatePrior a).mp ⟨b,hGreat⟩
  exact threeStateTwoPosterior_has_atom x (measure_mono_null (singleton_subset_iff.mpr hNon) (ae_iff.mp hAe))

def oneTwoThreeOdds : Finset ℝ := {1,2,3}

theorem printed_three_named_laws_one_two_three_not_equivalent :
    ∃ P : Fin 3→Measure (Fin 2), ∃ hP : ∀ i,IsProbabilityMeasure (P i),
    ∃ Q : Fin 3→Measure Δ₃, ∃ hQ : ∀ i,IsProbabilityMeasure (Q i),
      letI := hP
      letI := hQ
      (∃ C : Kernel Δ₃ (Fin 2),IsMarkovKernel C∧∀ i,C ∘ₘ Q i=P i) ∧
      (∀ a∈oneTwoThreeOdds,∀ i j,
        (∫ x,max (x.val i) (a*x.val j) ∂finitePosteriorLaw uniformThreeStatePrior P)=
        ∫ y,max (y.val i) (a*y.val j) ∂finitePosteriorLaw uniformThreeStatePrior Q) ∧
      ¬(∃ C : Kernel (Fin 2) Δ₃,IsMarkovKernel C∧∀ i,C ∘ₘ P i=Q i) := by
  classical
  have hPos : ∀ a∈oneTwoThreeOdds,0<a := by
    intro a ha
    simp only [oneTwoThreeOdds,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> norm_num
  have hOne : 1∈oneTwoThreeOdds := by simp [oneTwoThreeOdds]
  have hOther : ∃ a∈oneTwoThreeOdds,a≠1 := ⟨2,by simp [oneTwoThreeOdds],by norm_num⟩
  obtain ⟨P,hP,hNo⟩ := printed_three_states_two_outcomes_no_greatest oneTwoThreeOdds hPos hOne hOther
  let _ := hP
  let a := printedOriginalPosterior uniformThreeStatePrior P
  let panel := oddsPanel oneTwoThreeOdds
  let π := uniformThreeStatePrior
  have hSome : ∃ b, preservesPosteriorMenus panel π a b∧¬posteriorLawLE π b a := by
    by_contra! h
    exact hNo ⟨a,⟨posteriorLawLE_refl π a,fun _=>rfl⟩,h⟩
  obtain ⟨b,hb,hn⟩ := hSome
  obtain ⟨Q,hQ,hEq,hK,hScores⟩ := printed_actual_preserving_realization panel π P b hb
  let _ := hQ
  refine ⟨P,hP,Q,hQ,hK,?_,?_⟩
  · intro t ht i j
    have he := (oddsPanel_scores_eq oneTwoThreeOdds a (printedOriginalPosterior π Q)).mp hScores t ht i j
    unfold posteriorDecisionScore at he
    have hap : (a : Measure Δ₃)=finitePosteriorLaw uniformThreeStatePrior P := by
      unfold a printedOriginalPosterior
      rfl
    have haq : (printedOriginalPosterior π Q : Measure Δ₃)=finitePosteriorLaw uniformThreeStatePrior Q := by
      unfold printedOriginalPosterior π
      rfl
    simpa only [hap,haq,oddsMenuValue_exact] using he
  · intro hQtoP
    have h := (original_garbling_iff_posterior_martingale π Q P).mp hQtoP
    apply hn
    rw [← hEq]
    exact (posteriorLawLE_iff_martingale π _ _).mpr h

#print axioms printed_three_states_two_outcomes_no_greatest
#print axioms printed_three_named_laws_one_two_three_not_equivalent
end PrintedThreeStateOdds

section PrintedDistinctOddsPairs
local notation "Δ₃" => FinitePosteriorSimplex (Fin 3)

theorem posterior_mean_preserved_under_comparison (π : FullFiniteDecisionPrior (Fin 3))
    {a b : ProbabilityMeasure Δ₃} (h : posteriorLawLE π a b) (i : Fin 3) :
    (∫ x,x.val i ∂(a:Measure Δ₃))=∫ x,x.val i ∂(b:Measure Δ₃) := by
  obtain ⟨m,hm,hM⟩ := (posteriorLawLE_iff_martingale π a b).mp h
  have hmom := congrArg (fun η : Measure Δ₃=>η univ) (hM.2.2 i)
  simp only [Measure.fst_apply MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmom
  have hLin := lintegral_map (posteriorCoordWeight_measurable i) measurable_snd (μ := m)
  rw [show m.map Prod.snd=(b:Measure Δ₃) from hM.2.1] at hLin
  have he := hLin.trans hmom
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x : Δ₃=>x.property.1 i))
      (((measurable_pi_apply i).comp measurable_subtype_coe).aestronglyMeasurable),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x : Δ₃=>x.property.1 i))
      (((measurable_pi_apply i).comp measurable_subtype_coe).aestronglyMeasurable)]
  exact congrArg ENNReal.toReal he.symm

theorem oddsMenu_same_state_constant (π : FullFiniteDecisionPrior (Fin 3))
    {a b : ProbabilityMeasure Δ₃} (h : posteriorLawLE π a b) (t : ℝ) (i : Fin 3) :
    posteriorDecisionScore (oddsFiniteTest t i i) a=posteriorDecisionScore (oddsFiniteTest t i i) b := by
  have hFun (x : Δ₃) : posteriorMenuValue (oddsFiniteTest t i i) x=max 1 t*x.val i := by
    rw [oddsMenuValue_exact, max_mul_of_nonneg _ _ (x.property.1 i),one_mul]
  unfold posteriorDecisionScore
  simp_rw [hFun,integral_const_mul,posterior_mean_preserved_under_comparison π h i]

def preservesPrintedDistinctOdds (A : Finset ℝ) (π : FullFiniteDecisionPrior (Fin 3))
    (a b : ProbabilityMeasure Δ₃) : Prop :=
  posteriorLawLE π a b ∧ ∀ t∈A,∀ i j : Fin 3,i≠j→
    (∫ x,max (x.val i) (t*x.val j) ∂(a:Measure Δ₃))=
      ∫ y,max (y.val i) (t*y.val j) ∂(b:Measure Δ₃)

theorem preservesPrintedDistinctOdds_iff (A : Finset ℝ) (π : FullFiniteDecisionPrior (Fin 3))
    (a b : ProbabilityMeasure Δ₃) :
    preservesPrintedDistinctOdds A π a b ↔ preservesPosteriorMenus (oddsPanel A) π a b := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [oddsPanel_scores_eq]
  apply and_congr_right
  intro h
  constructor
  · intro hEq t ht i j
    by_cases hij : i=j
    · subst j
      exact oddsMenu_same_state_constant π h t i
    · simpa only [posteriorDecisionScore,oddsMenuValue_exact] using hEq t ht i j hij
  · intro hEq t ht i j _
    simpa only [posteriorDecisionScore,oddsMenuValue_exact] using hEq t ht i j

theorem printed_three_states_no_greatest_for_ordered_distinct_pairs
    (A : Finset ℝ) (hpos : ∀ a∈A,0<a) (hone : 1∈A) (hother : ∃ a∈A,a≠1) :
    ∃ P : Fin 3→Measure (Fin 2), ∃ hP : ∀ i,IsProbabilityMeasure (P i),
      letI := hP
      let a := printedOriginalPosterior uniformThreeStatePrior P
      ¬∃ b,preservesPrintedDistinctOdds A uniformThreeStatePrior a b ∧
        ∀ c,preservesPrintedDistinctOdds A uniformThreeStatePrior a c→
          posteriorLawLE uniformThreeStatePrior c b := by
  obtain ⟨P,hP,hNo⟩ := printed_three_states_two_outcomes_no_greatest A hpos hone hother
  let _ := hP
  let a := printedOriginalPosterior uniformThreeStatePrior P
  refine ⟨P,hP,?_⟩
  change ¬∃ b : ProbabilityMeasure Δ₃,preservesPrintedDistinctOdds A uniformThreeStatePrior a b ∧
    ∀ c,preservesPrintedDistinctOdds A uniformThreeStatePrior a c→posteriorLawLE uniformThreeStatePrior c b
  rintro ⟨b,hb,hAll⟩
  exact hNo ⟨b,(preservesPrintedDistinctOdds_iff A uniformThreeStatePrior a b).mp hb,
    fun c hc=>hAll c ((preservesPrintedDistinctOdds_iff A uniformThreeStatePrior a c).mpr hc)⟩

#print axioms printed_three_states_no_greatest_for_ordered_distinct_pairs
end PrintedDistinctOddsPairs

end
end InvariantsAndUniversality.MeasureGeometry
