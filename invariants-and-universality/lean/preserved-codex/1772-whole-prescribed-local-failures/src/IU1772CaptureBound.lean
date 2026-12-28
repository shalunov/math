import IU1772SuccessorSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def domainOf (e U A : ZFSet.{u}) := ZFSet.sep (fun i => ∃ a ∈ U, pair i a ∈ A) e

theorem first_bound (W : Space M) (he : Indexed M e) (re : Regular M e)
    (ht : Indexed M t) (te : t ∈ e) (ot : OrdinalSet t) (um : U ∈ M)
    (am : A ∈ M) (sub : A ⊆ prod e U) (b : Below M A t) :
    ∃ s ∈ e, A ⊆ prod s U := by
  let Y := domainOf e U A
  let R := pairSep (fun i z => ∃ a ∈ U, z = pair i a) Y A
  have v := two um am
  have ym : Y ∈ M := sep_mem W he.1 v _ (Test.someIn W (parameter v 0)
    (Test.edge W input.up Slot.new (parameter v 1).up))
  have rm : R ∈ M := relation W ym am v _ (Test.someIn W (parameter v 0).up.up
    (Test.pairIs W Slot.new.up.up Slot.new Slot.new.up))
  obtain ⟨G,gm,u,k,l⟩ := choose_relation W ym (indexed_below W ht am b) rm
  have jm := inter_mem W gm (W.prod ym am)
  have inj : Injects Y A (G ∩ prod Y A) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact fun _ r => (mem_inter.mp r).2
    · intro i iy
      obtain ⟨_,a,y,p⟩ := mem_sep.mp iy
      obtain ⟨z,za,q⟩ := l i iy _ p (rel_pair.mpr ⟨iy,p,a,y,rfl⟩)
      exact ⟨z,mem_inter.mpr ⟨q,pair_mem_prod.mpr ⟨iy,za⟩⟩,fun _ m => u _ _ _ (mem_inter.mp m).1 q⟩
    · intro i j z x y
      obtain ⟨a,_,l⟩ := (rel_pair.mp (k _ _ (mem_inter.mp x).1)).2.2
      obtain ⟨b,_,r⟩ := (rel_pair.mp (k _ _ (mem_inter.mp y).1)).2.2
      exact (pair_inj.mp (l.symm.trans r)).1
  have sm := compose_injections W ym am ht.1 (show Below M Y A from ⟨_,jm,inj⟩) b
  obtain ⟨s,s₀,ls⟩ := small_bound W he re ym (fun _ m => (mem_sep.mp m).1) ⟨_,te,ot,sm⟩
  refine ⟨_,s₀,?_⟩
  intro z p
  obtain ⟨i,x,a,y,rfl⟩ := mem_prod.mp (sub p)
  exact pair_mem_prod.mpr ⟨ls (mem_sep.mpr ⟨x,_,y,p⟩),y⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
end
