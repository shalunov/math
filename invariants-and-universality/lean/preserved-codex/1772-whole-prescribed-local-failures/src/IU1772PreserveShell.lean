import IU1772LocalminSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Shell (r A i f a : ZFSet.{u}) :=
  Unused i f a ∧ ∀ j ∈ r, ∀ b ∈ A, b ∈ prod j j → Unused i f b → a ∈ prod j j

section
variable {α : Type (u+1)} {c : Env M α} {d l w x : α → ZFSet.{u}} (W : Space M)
include W
def freeTest (hi : Slot c d) (hf : Slot c l) (ha : Slot c w) :
    Test c (fun v => Unused (d v) (l v) (w v)) :=
  Test.every W hi (Test.edge W Slot.new ha.up hf.up).not
end

theorem shell_defined (W : Space M) (rm : r ∈ M) (am : A ∈ M) :
    Defined M r A (Shell r A) := by
  intro X xm
  have v := two rm am
  exact relation W (W.prod rm xm) am v _
    (splitTest W Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f => Shell r A i f w.1)
      ((freeTest W Slot.new.up Slot.new Slot.new.up.up).and
        (Test.every W (parameter v 0).up.up.up.up
          (Test.every W (parameter v 1).up.up.up.up.up
            ((Test.prod W Slot.new.up Slot.new.up Slot.new).imp
              ((freeTest W Slot.new.up.up.up Slot.new.up.up Slot.new).imp
                (Test.prod W Slot.new.up Slot.new.up Slot.new.up.up.up.up)))))))

theorem shell_order (W : Space M) (H : Hyp M D L) (hr : Indexed M r)
    (ir : Initial M r) (high : High r r) :
    ∃ f ∈ M, Governed r (prod r r) f (Shell r (prod r r)) := by
  have p := Indexed.product W H hr hr
  have o := ir.1
  refine recursive W hr.1 o p (shell_defined W hr.1 p.1) ?_
  intro i h f fm q
  have v : ∃ x ∈ r, Unused i f (pair x i) := by
    by_contra! bad
    have im := indexed_part W hr o h
    let R := pairSep (fun x j => pair j (pair x i) ∈ f) r i
    have m := two fm im.1
    have rm : R ∈ M := relation W hr.1 im.1 m _
      (markTest W Slot.new Slot.new.up (parameter m 1).up.up (parameter m 0).up.up)
    apply ir.2 i h
    refine thin_relation W hr.1 im rm ?_ ?_
    · intro x hx
      have a := bad _ hx
      unfold Unused at a
      push Not at a
      obtain ⟨j,b,k⟩ := a
      exact ⟨_,b,rel_pair.mpr ⟨hx,b,k⟩⟩
    intro x y j e k
    obtain ⟨_,l,z⟩ := rel_pair.mp e
    exact (pair_inj.mp ((q.1.2 j l).unique z (rel_pair.mp k).2.2)).1
  obtain ⟨x,hx,free⟩ := v
  obtain ⟨j,je,xj,ij⟩ := join_cut o high hx h
  obtain ⟨k,⟨ke,⟨a,ar,ak,fr⟩,l⟩,_⟩ := o.least
    (d := fun k => ∃ a ∈ prod r r, a ∈ prod k k ∧ Unused i f a)
    ⟨j,je,_,pair_mem_prod.mpr ⟨hx,h⟩,pair_mem_prod.mpr ⟨xj,ij⟩,free⟩
  refine ⟨_,ar,fr,?_⟩
  intro m mr b br bm u
  rcases o.2.2 _ ke _ mr with d|d|d
  · obtain ⟨w,h,v,s,rfl⟩ := mem_prod.mp ak
    exact pair_mem_prod.mpr ⟨o.2.1 _ mr _ d _ h,o.2.1 _ mr _ d _ s⟩
  · exact d ▸ ak
  exact (l _ d ⟨b,br,bm,u⟩).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
end
