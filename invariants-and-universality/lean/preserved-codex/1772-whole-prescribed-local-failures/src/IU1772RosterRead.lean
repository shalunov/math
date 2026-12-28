import IU1772RosterCells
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

theorem reads_cell (W : Space M) (am : A ∈ M)
    (s : A ⊆ P.carrier) (k : Covers M P.carrier P.orderCode t F a A)
    {G : Set P.Conditions} (gen : Generic P G) :
    (∃ p ∈ G, p.val ∈ A) ↔ ∃ p ∈ G, pair a p.val ∈ F := by
  constructor
  · rintro ⟨p,g,h⟩
    exact (hit_read gen).mp ⟨_,g,k.2.1 _ h⟩
  rintro ⟨p,g,h⟩
  let Z := ZFSet.sep (fun r => ∃ q ∈ A, pair r q ∈ P.orderCode) P.carrier
  have v := two am P.order_mem
  have zm : Z ∈ M := sep_mem W P.carrier_mem v _
    (Test.someIn W (parameter v 0) (Test.edge W input.up Slot.new (parameter v 1).up))
  obtain ⟨q,l,y|no⟩ := meet_or_avoid W gen zm
  · obtain ⟨_,r,rA,u⟩ := mem_sep.mp y
    exact ⟨⟨r,s rA⟩,gen.upward l u,rA⟩
  obtain ⟨r,_,u,w⟩ := gen.directed g l
  obtain ⟨b,m,bad⟩ := k.2.2 _ r.property ⟨_,p.property,u,h⟩
  exfalso
  apply bad
  rintro ⟨z,hz,zr,zb⟩
  exact no ⟨z,hz⟩ (P.trans (p := ⟨z,hz⟩) (q := r) zr w)
    (mem_sep.mpr ⟨hz,b,m,zb⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
end
