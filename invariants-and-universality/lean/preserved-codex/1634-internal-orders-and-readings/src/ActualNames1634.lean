import GroundCoding1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M : ZFSet.{u}}

/- Construct a single hereditary name before choosing a filter. Its
valuation is the union of the indicated ground fibres in that filter. -/
variable (P : InternalForcing M) (B : GroundZF M) {X T : ZFSet.{u}}

def Reads (P : InternalForcing M) (X T σ : ZFSet.{u}) :=
  σ ∈ M ∧ HereditaryName P σ ∧ ∀ {G : Set P.Conditions}, Generic P G → ∀ x,
    x ∈ val P G σ ↔ x ∈ X ∧ ∃ p ∈ G, pair x p.val ∈ T

include B in
theorem read_set (hx : X ∈ M) (ht : T ∈ M) : ∃ σ, Reads P X T σ := by
  let U := ground_space P B
  have b := B.basic.checkFragment P
  obtain ⟨F,hF,h⟩ := checkGraph P b hx
  have cor := CheckFormula.correct P b.toGroundBase h.1
  have allX := (CheckFormula.entry P cor (CheckFormula.canonical P b.toGroundBase h)).2.2
  let A := sUnion (sUnion F)
  have ha : A ∈ M := b.sUnion (b.sUnion hF)
  have ha' (x) (hxx : x ∈ X) : checkName P x ∈ A :=
    mem_sUnion.mpr ⟨{x,checkName P x},mem_sUnion.mpr
      ⟨_,allX x hxx,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩
  let f := fun y p => ∃ x ∈ X, pair x y ∈ F ∧ pair x p ∈ T
  let σ := relation A P.carrier f
  have hv := (two hF ht).cons hx
  have hv' := (hv.cons P.carrier_mem).cons ha
  have hs : σ ∈ M := relation_mem U ha P.carrier_mem hv
    (Test.someIn U (parameter hv' 2).up.up
      ((Test.edge U Slot.new Slot.new.up.up (parameter hv' 3).up.up.up).and
        (Test.edge U Slot.new Slot.new.up (parameter hv' 4).up.up.up)))
  refine ⟨σ,hs,(hereditaryName_iff P _).mpr ?_,?_⟩
  · intro e he
    obtain ⟨_,y,_,p,hp,rfl,x,_,e,_⟩ := mem_sep.mp he
    have eq := (CheckFormula.entry P cor e).1
    exact ⟨y,⟨p,hp⟩,rfl,eq.symm ▸ hereditary_checkName P x⟩
  intro G g x
  rw [mem_val]
  constructor
  · rintro ⟨y,p,he,hp,rfl⟩
    obtain ⟨_,_,z,hz,ey,k⟩ := rel_mem.mp he
    rw [(CheckFormula.entry P cor ey).1,val_checkName P G g.nonempty]
    exact ⟨hz,p,hp,k⟩
  rintro ⟨hz,p,hp,k⟩
  exact ⟨_,p,rel_mem.mpr ⟨ha' _ hz,p.property,x,hz,allX _ hz,k⟩,hp,
    (val_checkName P G g.nonempty x).symm⟩

theorem reads_mem {G : Set P.Conditions}
    {σ} (h : Reads P X T σ) : val P G σ ∈ extension P G :=
  (mem_extension P G _).mpr ⟨_,h.1,h.2.1,rfl⟩

include B in
theorem order_truth {G : Set P.Conditions} (g : Generic P G)
    (a : Sentence) (v : Nat → ZFSet.{u}) (h : Names P v) :
    Holds (extension P G) (fun i => val P G (v i)) a ↔
      ∃ p ∈ G, Forces M P.carrier P.orderCode p.val v a :=
  forcing_truth B g a h

end IU1634.Internal
