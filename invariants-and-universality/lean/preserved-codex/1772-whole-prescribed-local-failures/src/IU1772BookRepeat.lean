import IU1772BookMatrices
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Book
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Scheduled (e X F : ZFSet.{u}) :=
  IsFunc e X F ∧ ∀ K ∈ X, ∀ i ∈ e, ∃ j ∈ e, i ∈ j ∧ pair j K ∈ F

theorem many (W : Space M) (c : Capacity M n t e) (xm : X ∈ M)
    (gm : g ∈ M) (inj : Injects (prod X e) e g) (k : K ∈ X) (ie : i ∈ e) :
    ∃ j ∈ e, i ∈ j ∧ ∃ y ∈ e, pair (pair K y) j ∈ g := by
  by_contra no
  have em := c.upper.tm
  have o := c.upper.rt.1.1
  obtain ⟨s,se,l⟩ := ordinal_step o ie (larger W c.lower.tm c.upper.nt c.lower.nt em c.upper.rt ie)
  let F := pairSep (fun y j => pair (pair K y) j ∈ g) e s
  have v := two (W.down xm k) gm
  have fm : F ∈ M := relation W em (W.down em se) v _
    (doubleEdge W (parameter v 0).up.up Slot.new.up Slot.new (parameter v 1).up.up)
  refine c.upper.rt.1.2 _ se ⟨F,fm,⟨rel_sub,?_⟩,?_⟩
  · intro y ye
    obtain ⟨j,p,u⟩ := inj.1.2 _ (pair_mem_prod.mpr ⟨k,ye⟩)
    have je := (pair_mem_prod.mp (inj.1.1 p)).2
    have js : j ∈ s := by
      rcases o.2.2 _ je _ ie with a|a|a
      · exact l.2.1 _ a
      · exact a.symm ▸ l.1
      exact (no ⟨j,je,a,y,ye,p⟩).elim
    exact ⟨_,rel_pair.mpr ⟨ye,js,p⟩,fun _ q => u _ (rel_pair.mp q).2.2⟩
  exact fun _ _ _ a b => (pair_inj.mp (inj.2 _ _ _ (rel_pair.mp a).2.2 (rel_pair.mp b).2.2)).2

theorem schedule (W : Space M) (c : Capacity M n t e)
    (p : Fits M e X) (empty : (∅ : ZFSet.{u}) ∈ X) :
    ∃ F ∈ M, Scheduled e X F := by
  obtain ⟨g,gm,b⟩ := (c.join W p (c.top W)).2
  let Eval := fun j K => ∃ y ∈ e, pair (pair K y) j ∈ g
  let F := pairSep (fun j K => Eval j K ∨ K = ∅ ∧ ∀ L ∈ X, ¬Eval j L) e X
  have v := ((two c.upper.tm gm).cons (W.down p.1 empty)).cons p.1
  have fm : F ∈ M := relation W c.upper.tm p.1 v _
    ((Test.someIn W (parameter v 2).up.up
      (doubleEdge W Slot.new.up Slot.new Slot.new.up.up (parameter v 3).up.up.up)).or
        ((Test.eq Slot.new (parameter v 1).up.up).and
          (Test.every W (parameter v 0).up.up
            (Test.someIn W (parameter v 2).up.up.up (doubleEdge W Slot.new.up Slot.new
              Slot.new.up.up.up (parameter v 3).up.up.up.up)).not)))
  refine ⟨F,fm,⟨rel_sub,?_⟩,?_⟩
  · intro j je
    by_cases s : ∃ K ∈ X, Eval j K
    · obtain ⟨K,k,y,ye,q⟩ := s
      refine ⟨K,rel_pair.mpr ⟨je,k,.inl ⟨_,ye,q⟩⟩,?_⟩
      intro L l
      rcases (rel_pair.mp l).2.2 with ⟨_,_,h⟩|⟨_,u⟩
      · exact (pair_inj.mp (b.2 _ _ _ h q)).1
      exact (u _ k ⟨y,ye,q⟩).elim
    refine ⟨∅,rel_pair.mpr ⟨je,empty,.inr ⟨rfl,fun _ k u => s ⟨_,k,u⟩⟩⟩,?_⟩
    intro L l
    obtain ⟨_,k,u⟩ := rel_pair.mp l
    exact (u.resolve_left (fun d => s ⟨L,k,d⟩)).1
  intro K k i ie
  obtain ⟨j,je,a,q⟩ := many W c p.1 gm b k ie
  exact ⟨j,je,a,rel_pair.mpr ⟨je,k,.inl q⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Book
end
