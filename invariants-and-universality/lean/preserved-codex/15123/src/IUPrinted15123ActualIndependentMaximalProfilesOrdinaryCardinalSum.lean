import IUPrinted15123ActualFinitePowerDominanceAndMaximalProfileClasses

open scoped Cardinal Classical

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v

noncomputable section

variable {σ : Signature.{v}} {m : ℕ}
variable (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)]

abbrev MaximalProfileBase (q : MaximalProfileClasses (σ:=σ) A) :=
  ProfileProduct (σ:=σ) A (profileRepresentative (σ:=σ) A q.val)

theorem profile_residual_in_maximal (S : OrderedProfile (σ:=σ) A) (q : MaximalProfileClasses (σ:=σ) A)
    (h : profileClass (σ:=σ) A S ≤ q.val) :
    IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) (ProfileProduct (σ:=σ) A S) :=
  (profileDominates_iff_residual (σ:=σ) A S (profileRepresentative (σ:=σ) A q.val)).mp
    ((profileClass_le_iff (σ:=σ) A S (profileRepresentative (σ:=σ) A q.val)).mp
      ((profileClass_rep (σ:=σ) A q.val).symm ▸ h))

structure MixedResidualCarrier where
  Carrier : Type u
  [instAlgebra : AlgebraOf σ Carrier]
  mixed : IsMixedResidual (σ:=σ) A Carrier

attribute [instance] MixedResidualCarrier.instAlgebra

def MixedResidualCoverFamily («λ» κ : Cardinal.{u}) {J : Type u}
    (H : J→MixedResidualCarrier (σ:=σ) A) : Prop :=
  (∀ j,#((H j).Carrier) ≤ κ) ∧
    ∀ (G : Type u) [AlgebraOf σ G], IsMixedResidual (σ:=σ) A G → #G ≤ «λ» →
      ∃ (j : J) (e : Hom σ G (H j).Carrier), Function.Injective e.toFun

def MixedResidualHostCosts («λ» κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {a | ∃ (J : Type u) (H : J→MixedResidualCarrier (σ:=σ) A), #J = a ∧ MixedResidualCoverFamily (σ:=σ) A «λ» κ H}

def mixedFromMaximal (q : MaximalProfileClasses (σ:=σ) A) (H : ResidualCarrier σ (MaximalProfileBase (σ:=σ) A q)) :
    MixedResidualCarrier (σ:=σ) A where
  Carrier := H.Carrier
  instAlgebra := H.instAlgebra
  mixed := (isMixedResidual_iff_some_profile (σ:=σ) A).mpr ⟨profileRepresentative (σ:=σ) A q.val,H.residual⟩

theorem profileConstant_injective {P B : Type u} [AlgebraOf σ P]
    [BooleanAlgebra B] [Nontrivial B] :
    Function.Injective (BooleanPower.constHom (σ:=σ) (A:=P) (B:=B)).toFun := by
  obtain ⟨p,_⟩ := StonePoint.point_of_nonzero (show (⊤ : B) ≠ ⊥ from top_ne_bot)
  intro a b h
  exact congrArg (fun f : BooleanPower B P=>f p) h

private theorem cost_sum_is_upper («λ» κ : Cardinal.{u})
    (cost : MaximalProfileClasses (σ:=σ) A→Cardinal.{u})
    (hMem : ∀ q,cost q ∈ ResidualHostCosts (σ:=σ) (MaximalProfileBase (σ:=σ) A q) «λ» κ) :
    Cardinal.sum cost ∈ MixedResidualHostCosts (σ:=σ) A «λ» κ := by
  have hm (q : MaximalProfileClasses (σ:=σ) A) :
      ∃ (J : Type u) (H : J → ResidualCarrier σ (MaximalProfileBase (σ:=σ) A q)),
        #J = cost q ∧ ResidualCoverFamily (σ:=σ) (MaximalProfileBase (σ:=σ) A q) «λ» κ H := hMem q
  choose J H hJ hH using hm
  let F : (Σ q,J q)→MixedResidualCarrier (σ:=σ) A := fun j=>mixedFromMaximal A j.1 (H j.1 j.2)
  refine ⟨(Σ q,J q),F,?_,⟨fun j=>(hH j.1).1 j.2,?_⟩⟩
  · calc
      #(Σ q,J q) = Cardinal.sum (fun q=>#(J q)) := Cardinal.mk_sigma J
      _ = Cardinal.sum cost := congrArg Cardinal.sum (funext hJ)
  · intro G _ hG hg
    obtain ⟨S,hS⟩ := (isMixedResidual_iff_some_profile (σ:=σ) A).mp hG
    obtain ⟨q,hq⟩ := everyProfile_below_maximal_class (σ:=σ) A S
    have hMax : IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) G :=
      residual_trans hS (profile_residual_in_maximal A S q hq)
    obtain ⟨j,e,he⟩ := (hH q).2 G hMax hg
    exact ⟨⟨q,j⟩,e,he⟩

/-- A host is assigned to *one* actual maximal component. A constant copy
of the genuine finite profile product detects that ownership for every
cofinal Boolean-power guest. The actual fibers partition the host roster;
the cardinal inequality is an indexed sum, not a maximum. -/
theorem independent_maximal_profile_cost_sum («λ» κ : Cardinal.{u})
    (hlam : Cardinal.aleph0 ≤ «λ»)
    (cost : MaximalProfileClasses (σ:=σ) A→Cardinal.{u})
    (hLeast : ∀ q, IsLeast (ResidualHostCosts (σ:=σ) (MaximalProfileBase (σ:=σ) A q) «λ» κ) (cost q)) :
    IsLeast (MixedResidualHostCosts (σ:=σ) A «λ» κ) (Cardinal.sum cost) := by
  refine ⟨cost_sum_is_upper A «λ» κ cost (fun q=>(hLeast q).1),?_⟩
  rintro b ⟨J,H,hJ,hCover⟩
  let P (j : J) : OrderedProfile (σ:=σ) A :=
    Classical.choose ((isMixedResidual_iff_some_profile (σ:=σ) A).mp (H j).mixed)
  have hP (j : J) : IsResidualOf σ (ProfileProduct (σ:=σ) A (P j)) (H j).Carrier :=
    Classical.choose_spec ((isMixedResidual_iff_some_profile (σ:=σ) A).mp (H j).mixed)
  let dest (j : J) : MaximalProfileClasses (σ:=σ) A := Classical.choose (everyProfile_below_maximal_class (σ:=σ) A (P j))
  have hDest (j : J) : profileClass (σ:=σ) A (P j) ≤ (dest j).val :=
    Classical.choose_spec (everyProfile_below_maximal_class (σ:=σ) A (P j))
  let Fiber (q : MaximalProfileClasses (σ:=σ) A) := {j : J // dest j=q}
  have hF (q : MaximalProfileClasses (σ:=σ) A) (j : Fiber q) :
      IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) (H j.val).Carrier := by
    have hq : profileClass (σ:=σ) A (P j.val) ≤ q.val := by
      exact (hDest j.val).trans_eq (congrArg Subtype.val j.property)
    exact residual_trans (hP j.val) (profile_residual_in_maximal A (P j.val) q hq)
  have hLC (q : MaximalProfileClasses (σ:=σ) A) : cost q ≤ #(Fiber q) := by
    let Hq (j : Fiber q) : ResidualCarrier σ (MaximalProfileBase (σ:=σ) A q) :=
      { Carrier := (H j.val).Carrier,instAlgebra := (H j.val).instAlgebra,residual := hF q j }
    apply (hLeast q).2
    refine ⟨Fiber q,Hq,rfl,⟨fun j=>hCover.1 j.val,?_⟩⟩
    intro G _ hG hg
    obtain ⟨B,_,hB,e,he⟩ := residual_enlarges_to_booleanPower_at_same_bound hG «λ» hlam hg
    have hMixed : IsMixedResidual (σ:=σ) A (BooleanPower B.Carrier (MaximalProfileBase (σ:=σ) A q)) :=
      (isMixedResidual_iff_some_profile (σ:=σ) A).mpr ⟨profileRepresentative (σ:=σ) A q.val,booleanPower_isResidual⟩
    obtain ⟨j,f,hf⟩ := hCover.2 _ hMixed hB
    let c : Hom σ (MaximalProfileBase (σ:=σ) A q) (BooleanPower B.Carrier (MaximalProfileBase (σ:=σ) A q)) :=
      BooleanPower.constHom
    have hc : Function.Injective c.toFun := profileConstant_injective
    have hDom : ProfileDominates (σ:=σ) A (profileRepresentative (σ:=σ) A q.val) (P j) :=
      (profileDominates_iff_residual (σ:=σ) A (profileRepresentative (σ:=σ) A q.val) (P j)).mpr
        (residual_restrict (BooleanPower.compose f c) (hf.comp hc) (hP j))
    have hLe : q.val ≤ profileClass (σ:=σ) A (P j) := by
      rw [←profileClass_rep (σ:=σ) A q.val]
      exact (profileClass_le_iff (σ:=σ) A _ _).mpr hDom
    have hq : q.val ≤ (dest j).val := hLe.trans (hDest j)
    have hTag : dest j = q := Subtype.ext (le_antisymm (q.property hq) hq)
    exact ⟨⟨j,hTag⟩,BooleanPower.compose f e,hf.comp he⟩
  calc
    Cardinal.sum cost ≤ Cardinal.sum (fun q=>#(Fiber q)) := Cardinal.sum_le_sum _ _ hLC
    _ = #(Σ q,Fiber q) := (Cardinal.mk_sigma Fiber).symm
    _ = #J := Cardinal.mk_congr (Equiv.sigmaFiberEquiv dest)
    _ = b := hJ

theorem independent_maximal_profile_least_number («λ» κ : Cardinal.{u})
    (hlam : Cardinal.aleph0 ≤ «λ»)
    (cost : MaximalProfileClasses (σ:=σ) A→Cardinal.{u})
    (hLeast : ∀ q, IsLeast (ResidualHostCosts (σ:=σ) (MaximalProfileBase (σ:=σ) A q) «λ» κ) (cost q)) :
    sInf (MixedResidualHostCosts (σ:=σ) A «λ» κ) = Cardinal.sum cost :=
  (independent_maximal_profile_cost_sum A «λ» κ hlam cost hLeast).csInf_eq

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
