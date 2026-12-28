import IU1772RosterMaximal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Covers (M C O t F a A : ZFSet.{u}) :=
  Below M A t ∧ (∀ p ∈ A, Hit C O F a p) ∧
    (∀ p ∈ C, Hit C O F a p → ∃ q ∈ A, ¬ Opposed C O p q)

section
variable {α : Type (u+1)} {c : Env M α} {d l h b g r : α → ZFSet.{u}} (W : Space M)
include W
def coversTest (hc : Slot c d) (ho : Slot c l) (ht : Slot c h) (hf : Slot c b)
    (ha : Slot c g) (hu : Slot c r) :
    Test c (fun v => Covers M (d v) (l v) (h v) (b v) (g v) (r v)) :=
  (Test.Below W hu ht).and
    ((Test.every W hu (hitTest W hc.up ho.up hf.up ha.up Slot.new)).and
      (Test.every W hc ((hitTest W hc.up ho.up hf.up ha.up Slot.new).imp
        (Test.someIn W hu.up (apartTest W hc.up.up ho.up.up Slot.new.up Slot.new).not))))
end

variable {P : InternalForcing M}

theorem choose_cells (W : Space M) (h : Hyp M D L) (ix : Indexed M P.carrier)
    (em : e ∈ M) (ne : Next M t e) (cc : ChainCondition P e) (xm : X ∈ M) (fm : F ∈ M)
    (pc : Pow M P.carrier Y) :
    ∃ f ∈ M, IsFunc X Y f ∧
      ∀ a A, pair a A ∈ f → Covers M P.carrier P.orderCode t F a A := by
  have v := ((two P.carrier_mem P.order_mem).cons (W.down em ne.1)).cons fm
  let R := pairSep (Covers M P.carrier P.orderCode t F) X Y
  have rm : R ∈ M := relation W xm pc.1 v _ (coversTest W (parameter v 2).up.up
    (parameter v 3).up.up (parameter v 1).up.up (parameter v 0).up.up Slot.new.up Slot.new)
  have all (a) (ax : a ∈ X) : ∃ A ∈ Y, pair a A ∈ R := by
    let Z := ZFSet.sep (Hit P.carrier P.orderCode F a) P.carrier
    have u := v.cons (W.down xm ax)
    have zm : Z ∈ M := sep_mem W P.carrier_mem u _ (hitTest W
      (parameter u 3) (parameter u 4) (parameter u 1) (parameter u 0) input)
    have zs : Z ⊆ P.carrier := fun _ m => (mem_sep.mp m).1
    obtain ⟨A,am,b,s,_,k⟩ := maximal_exists W ix em ne cc zm zs
    have ay := (pc.2 A).mpr ⟨am,fun _ m => zs (s m)⟩
    exact ⟨A,ay,rel_pair.mpr ⟨ax,ay,b,fun _ m => (mem_sep.mp (s m)).2,
      fun p l r => k p (mem_sep.mpr ⟨l,r⟩)⟩⟩
  obtain ⟨f,m,k,s⟩ := selected_fn W xm (Indexed.power W h ix pc) rm all
  exact ⟨_,m,k,fun _ _ p => (rel_pair.mp (s _ _ p)).2.2⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
end
