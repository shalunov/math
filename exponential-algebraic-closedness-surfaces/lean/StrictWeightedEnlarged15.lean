module
public import StrictJointRegularBlock15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15
open Hol Return14 Rows
variable {n:ℕ} {V:Set (Point n)}
def productBase (S:Set (Vec n)) (h:ℕ):Set (Vec (n+h)):={z|firstBlock z∈S}
def physicalSlot {h:ℕ} (w:WeightedContact V) (L:Rows h n) (z:Vec 3):Vec (n+h):=
  Fin.append (jointPhysical w z) (expo (addMap L (jointPhysical w z)))
@[simp] theorem first_append {a h:ℕ} (x:Vec a) (y:Vec h):firstBlock (Fin.append x y)=x:=
  funext (fun i=>Fin.append_left ..)

/-- Once an actual weighted contact on the original surface is supplied,
the entire enlarged-base freezing stage is unconditional. The rank, lattice
of regular rows, evaluations at physical graph points, and orders of every
finite set of mixed records are constructed; the maximal block is chosen
before any records or new imaginary centers. -/
theorem weighted_enlarged_freeze (surf:Surface V) (w:WeightedContact V) (onB:w.onBase) (v:Fin 2→ℝ) (box:v∈w.box):
    ∃D:FullBlock (jointPhysical w) (center v),Indep D.L ∧
      ∃τ:Vec 3→CoordRing (productBase (addClosure V) D.h)→ₐ[ℂ]ℂ,
        (∀ᶠ z in 𝓝 (center v),z 0≠0→baseSlot _ (τ z)=physicalSlot w D.L z) ∧
        ∀{J:Type} [Fintype J] (A Q:J→CoordRing (productBase (addClosure V) D.h)),(∀j,Q j≠0)→
          ∀c:CoordRing (productBase (addClosure V) D.h),c≠0→
            ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 v,∀ᶠ x in 𝓝 (center b),CoefficientsOn τ A Q c x k u:=by
  obtain ⟨D⟩:=full_block (jointPhysical w) (center v)
  let S:=addClosure V
  let B:=productBase S D.h
  let F:=physicalSlot w D.L
  have sp:ClosedPrime S:=Pivot15.additive_prime surf.1.2.1
  obtain ⟨s,hs⟩:=sp.1
  have ne:B.Nonempty:=⟨Fin.append s (fun _=>1),by show firstBlock _∈S;simpa only [first_append] using hs⟩
  let τ (z:Vec 3):CoordRing B→ₐ[ℂ]ℂ:=if hz:F z∈B then atPoint B (F z) hz else atPoint B ne.choose ne.choose_spec
  have inO:imagCenter v∈w.O:=w.inside v box
  have physical:∀ᶠ z in 𝓝 (center v),z 0≠0→baseSlot B (τ z)=F z:=by
    filter_upwards [joint_complex_onBase sp w onB v inO] with z base z0
    have hit:F z∈B:=by change firstBlock (Fin.append _ _)∈S;rw [first_append];exact base z0
    funext i;simp only [τ,dif_pos hit,baseSlot,atPoint_var]
  choose U au eu using D.regular
  refine ⟨D,D.rank,τ,physical,?_⟩
  intro J _ A Q nq c nc
  apply freeze_contact surf w onB D.L D.rank B (fun _ hu=>hu) τ v box U au _ A Q nq c nc
  filter_upwards [physical,eventually_all.mpr eu] with z hz ez nz
  have eq (j:Fin D.h):U j z=lin (D.L j) (jointPhysical w z):=ez j nz
  refine ⟨(hz nz).trans ?_,eq⟩
  unfold F physicalSlot;congr 1;funext j;rw [eq];rfl

end EAC.ResultI.StrictCone.Freeze15
end
