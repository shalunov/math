import IU1772RosterApart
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

theorem maximal_exists (W : Space M) (ix : Indexed M P.carrier)
    (em : e ∈ M) (ne : Next M t e) (cc : ChainCondition P e) (xm : X ∈ M)
    (s : X ⊆ P.carrier) :
    ∃ A ∈ M, Below M A t ∧ Maximal P.carrier P.orderCode X A := by
  have o := ne.2.1.1
  by_contra! fail
  have step : ∀ i ∈ e, ∀ f ∈ M, Governed i P.carrier f (More P.carrier P.orderCode X) →
      ∃ z ∈ P.carrier, More P.carrier P.orderCode X i f z := by
    intro i ie f fm k
    have im := W.down em ie
    let A := ZFSet.sep (fun p => ∃ j ∈ i, pair j p ∈ f) X
    have v := two im fm
    have am : A ∈ M := sep_mem W xm v _ (Test.someIn W (parameter v 0)
      (Test.edge W Slot.new input.up (parameter v 1).up))
    have sub : A ⊆ X := fun _ l => (mem_sep.mp l).1
    have row {p j} (a : pair j p ∈ f) : p ∈ A := by
      have r := (pair_mem_prod.mp (k.1.1 a)).1
      exact mem_sep.mpr ⟨(k.2 _ r _ a).1,_,r,a⟩
    have apart {p q j l} (a : pair j p ∈ f) (b : pair l q ∈ f)
        (r : ZFSet.{u}) (hr : r ∈ P.carrier) (u : pair r p ∈ P.orderCode)
        (w : pair r q ∈ P.orderCode) : j = l := by
      have ji := (pair_mem_prod.mp (k.1.1 a)).1
      have li := (pair_mem_prod.mp (k.1.1 b)).1
      rcases (o.sub ie).2.2 _ ji _ li with m|m|m
      · exact (disjoint k b a m ⟨_,hr,w,u⟩).elim
      · exact m
      exact (disjoint k a b m ⟨_,hr,u,w⟩).elim
    let R := pairSep (fun p j => pair j p ∈ f) A i
    have rm : R ∈ M := relation W am im v _ (Test.edge W Slot.new Slot.new.up (parameter v 1).up.up)
    have inj : Injects A i R := by
      refine ⟨⟨rel_sub,?_⟩,?_⟩
      · intro p pa
        obtain ⟨px,j,ji,b⟩ := mem_sep.mp pa
        have pp : pair p p ∈ P.orderCode := P.refl ⟨_,s px⟩
        exact ⟨j,rel_pair.mpr ⟨pa,ji,b⟩,
          fun _ k' => apart (rel_pair.mp k').2.2 b p (s px) pp pp⟩
      intro p q j a b
      obtain ⟨_,ji,k'⟩ := rel_pair.mp a
      obtain ⟨_,_,u⟩ := k.1.2 j ji
      exact (u _ k').trans (u _ (rel_pair.mp b).2.2).symm
    have small := to_previous W em ne am (show SmallIn M e A from ⟨i,ie,o.sub ie,R,rm,inj⟩)
    by_contra! no
    refine fail A am small ⟨sub,?_,?_⟩
    · intro p pa q qa neq m
      obtain ⟨r,hr,u,w⟩ := m
      obtain ⟨_,j,ji,a⟩ := mem_sep.mp pa
      obtain ⟨_,l,_,b⟩ := mem_sep.mp qa
      have eq := apart a b r hr u w
      subst l
      obtain ⟨_,_,v⟩ := k.1.2 _ ji
      exact neq ((v _ a).trans (v _ b).symm)
    intro p px
    by_contra! all
    exact no p (s px) ⟨px,fun _ _ _ _ k' => all _ (row k')⟩
  obtain ⟨f,fm,k⟩ := recursive W em o ix (more_defined W P em xm) step
  obtain ⟨_,_,_,_,ij,_,_,a,b,r,u,w⟩ := cc f fm k.1
  exact disjoint k b a ij ⟨_,r.property,w,u⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Roster
end
