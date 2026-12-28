import IU1772RosterRead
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

variable {P : InternalForcing M}

theorem compress (W : Space M) (h : Hyp M D L) (ix : Indexed M P.carrier)
    (em : e ∈ M) (ne : Next M t e) (cc : ChainCondition P e) (xm : X ∈ M) (fm : F ∈ M) :
    ∃ K ∈ M, K ⊆ prod X P.carrier ∧
      (∀ a ∈ X, payload P.carrier K a ∈ M ∧ Below M (payload P.carrier K a) t) ∧
      ∀ G : Set P.Conditions, Generic P G → ∀ a ∈ X,
        (∃ p ∈ G, pair a p.val ∈ K) ↔ ∃ p ∈ G, pair a p.val ∈ F := by
  obtain ⟨Y,pc⟩ := W.power P.carrier_mem
  obtain ⟨f,m,k,l⟩ := choose_cells W h ix em ne cc xm fm pc
  let K := pairSep (fun a p => ∃ A ∈ Y, pair a A ∈ f ∧ p ∈ A) X P.carrier
  have v := two m pc.1
  have km : K ∈ M := relation W xm P.carrier_mem v _ (Test.someIn W (parameter v 1).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v 0).up.up.up).and
      (Test.mem Slot.new.up Slot.new)))
  have row {a} (ax : a ∈ X) :
      payload P.carrier K a ∈ M ∧ Covers M P.carrier P.orderCode t F a (payload P.carrier K a) := by
    obtain ⟨A,r,u⟩ := k.2 a ax
    have ay := (pair_mem_prod.mp (k.1 r)).2
    obtain ⟨am,s⟩ := (pc.2 _).mp ay
    have eq : payload P.carrier K a = A := by
      apply ZFSet.ext
      intro p
      rw [payload_iff,rel_pair]
      constructor
      · rintro ⟨_,_,_,B,_,b,y⟩
        exact u B b ▸ y
      exact fun p => ⟨s p,ax,s p,A,ay,r,p⟩
    rw [eq]
    exact ⟨am,l _ _ r⟩
  refine ⟨_,km,rel_sub,fun _ ax => ⟨(row ax).1,(row ax).2.1⟩,?_⟩
  intro G g a ax
  have eq := reads_cell W (row ax).1 (fun _ q => (payload_iff.mp q).1) (row ax).2 g
  exact Iff.trans (exists_congr fun p => and_congr_right fun _ =>
    (payload_iff.trans (and_iff_right p.property)).symm) eq

end MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
end
