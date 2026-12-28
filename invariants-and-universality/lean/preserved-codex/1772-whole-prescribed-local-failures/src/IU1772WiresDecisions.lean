import IU1772WiresTickets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def requests (C O T I X B : ZFSet.{u}) :=
  pairSep (fun i p => ∀ u ∈ X, pair u i ∈ B → Decided C O T u p) I C

theorem decide_short (W : Space M) {P : InternalForcing M} (hn : n ∈ M) (o : OrdinalSet n)
    (idx : Indexed M P.carrier) (closed : ClosedAt P n)
    (tm : T ∈ M) (xm : X ∈ M) (small : SmallIn M n X) (p : P.Conditions) :
    ∃ q, P.le q p ∧ ∀ a ∈ X, Decided P.carrier P.orderCode T a q.val := by
  obtain ⟨I,hi,_,B,bm,inj⟩ := small
  let A := requests P.carrier P.orderCode T I X B
  have v := (((two xm bm).cons tm).cons P.order_mem).cons P.carrier_mem
  have am : A ∈ M := relation W (W.down hn hi) P.carrier_mem v _
    (Test.every W (parameter v 3).up.up
      ((Test.edge W Slot.new Slot.new.up.up (parameter v 4).up.up.up).imp
        ((Signed.hitTest W (parameter v 0).up.up.up (parameter v 1).up.up.up
          (parameter v 2).up.up.up Slot.new Slot.new.up).or
        (negTest W (parameter v 0).up.up.up (parameter v 1).up.up.up
          (parameter v 2).up.up.up Slot.new Slot.new.up))))
  have dense : DenseList P I A := by
    intro i hi p
    by_cases h : ∃ u ∈ X, pair u i ∈ B
    · obtain ⟨u,_,m⟩ := h
      obtain ⟨q,l,k⟩ := decide_one P p T u
      refine ⟨q,l,rel_pair.mpr ⟨hi,q.property,?_⟩⟩
      intro a _ e
      rw [inj.2 _ _ _ e m]
      exact k
    exact ⟨p,P.refl p,rel_pair.mpr ⟨hi,p.property,fun u k b => (h ⟨u,k,b⟩).elim⟩⟩
  obtain ⟨_,_,_,q,l,sol⟩ := meet_list W hn o idx closed hi am dense p
  refine ⟨q,l,?_⟩
  intro a e
  obtain ⟨i,k,_⟩ := inj.1.2 _ e
  obtain ⟨v,_,r,vq⟩ := sol i (pair_mem_prod.mp (inj.1.1 k)).2
  exact decided_mono vq ((rel_pair.mp r).2.2 a e k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
