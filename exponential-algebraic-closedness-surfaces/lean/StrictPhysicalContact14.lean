module
public import StrictRealHit14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {W : Set (Point n)} {A : Rows 2 n}

def realVector (x : Vec n) : Fin n → ℝ := fun j => (x j).re

/-- Only actual points are requested, independently for each parameter.
There is no coherent, smooth, continuous or even measurable choice in
this definition. Faces are retained by using the closed sign cone. -/
def physicalContact (W : Set (Point n)) (X : Set (Vec n)) (A : Rows 2 n) : Set (Fin 2 → ℝ) :=
  {v | ∃ x ∈ X, addMap A x = imaginaryBase v ∧ realVector x ∈ closure (RegularFlat W A)}

theorem ordinary_of_open_physical_contact (hx : ClosedPrime X) (dim : ¬AtLeast X id 3)
    (ind : Indep A) (dom : Dominant X (addMap A)) {U : Set (Fin 2 → ℝ)} (uo : IsOpen U)
    (un : U.Nonempty) (physical : U ⊆ physicalContact W X A) : OrdinarySheet W X := by
  classical
  obtain ⟨v,vin,r,hr,J,fi,s,analytic,distinct,cover⟩ := sheet_bank_in_open hx dim dom U uo un
  let B := ball (imaginaryBase v) r
  let K := U ∩ imaginaryBase ⁻¹' B
  have op : IsOpen K := uo.inter (isOpen_ball.preimage continuous_imaginaryBase)
  have kv : v ∈ K := ⟨vin,mem_ball_self hr⟩
  have : Nonempty K := ⟨⟨v,kv⟩⟩
  have : BaireSpace K := op.baireSpace
  let F := integralRows A
  let Z (i : J) := {y : K | s i (imaginaryBase y.val) ∈ X ∧
    F (s i (imaginaryBase y.val)) = imaginaryBase y.val ∧
    realVector (s i (imaginaryBase y.val)) ∈ closure (RegularFlat W A)}
  have cIm : Continuous (fun y : K => imaginaryBase y.val) :=
    continuous_imaginaryBase.comp continuous_subtype_val
  have cl (i : J) : IsClosed (Z i) := by
    have ct : Continuous (fun y : K => s i (imaginaryBase y.val)) := continuous_iff_continuousAt.mpr
      fun z => (analytic i _ z.2.2).continuousAt.comp (f := fun y : K => imaginaryBase y.val) cIm.continuousAt
    have cre : Continuous (realVector : Vec n → Fin n → ℝ) := by unfold realVector; fun_prop
    exact ((prime_usual_closed hx).preimage ct).inter
      ((isClosed_eq (F.toContinuousLinearMap.continuous.comp ct) cIm).inter (isClosed_closure.preimage (cre.comp ct)))
  have all : (⋃ i, Z i) = univ := eq_univ_of_forall fun y => by
    obtain ⟨x,hx,eq,hit⟩ := physical y.2.1
    obtain ⟨i,he⟩ := cover x hx (eq ▸ y.2.2)
    have sy : s i (imaginaryBase y.val) = x := eq ▸ he
    exact mem_iUnion.mpr ⟨i,by
      change s i (imaginaryBase y.val) ∈ X ∧ F (s i (imaginaryBase y.val)) = imaginaryBase y.val ∧ _
      rw [sy]
      exact ⟨hx,(integralRows_apply _ _).trans eq,hit⟩⟩
  obtain ⟨i,t,ht⟩ := nonempty_interior_of_iUnion_of_closed cl all
  let O := (Subtype.val : K → Fin 2 → ℝ) '' interior (Z i)
  have oo : IsOpen O := op.isOpenMap_subtype_val _ isOpen_interior
  have inO : t.val ∈ O := ⟨t,ht,rfl⟩
  have prop (y : Fin 2 → ℝ) (hy : y ∈ O) : imaginaryBase y ∈ B ∧
      s i (imaginaryBase y) ∈ X ∧ F (s i (imaginaryBase y)) = imaginaryBase y ∧
      realVector (s i (imaginaryBase y)) ∈ closure (RegularFlat W A) := by
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨b.2.2,(show b ∈ Z i from interior_subset hb)⟩
  have ev : ∀ᶠ y in 𝓝 t.val, s i (imaginaryBase y) ∈ X ∧ F (s i (imaginaryBase y)) = imaginaryBase y :=
    mem_of_superset (oo.mem_nhds inO) (fun y hy => ⟨(prop y hy).2.1,(prop y hy).2.2.1⟩)
  have br := real_hit_makes_branch hx isOpen_ball (convex_ball _ _).isPreconnected s analytic distinct cover t.2.2 ev
  exact ⟨A,ind,dom,B,isOpen_ball,s i,br,O,⟨t.val,inO⟩,oo,fun y hy => ⟨(prop y hy).1,(prop y hy).2.2.2⟩⟩

/-- Exact equivalence, including boundary contacts. The analytic coherence
of a sheet is automatic exactly when actual contacts project over a
nonempty real open set. -/
theorem ordinary_iff_physical_interior (hx : ClosedPrime X) (dim : ¬AtLeast X id 3) :
    OrdinarySheet W X ↔ ∃ A : Rows 2 n, Indep A ∧ Dominant X (addMap A) ∧
      (interior (physicalContact W X A)).Nonempty := by
  constructor
  · rintro ⟨A,hi,dom,O,op,s,br,B,bn,bo,contact⟩
    refine ⟨A,hi,dom,bn.mono (bo.subset_interior_iff.mpr ?_)⟩
    intro y yB
    obtain ⟨iy,hy⟩ := contact y yB
    exact ⟨s (imaginaryBase y),(br _ iy).2.1,(br _ iy).2.2.1,hy⟩
  · rintro ⟨A,hi,dom,openHit⟩
    exact ordinary_of_open_physical_contact hx dim hi dom isOpen_interior openHit interior_subset

end EAC.ResultI.StrictCone
end
