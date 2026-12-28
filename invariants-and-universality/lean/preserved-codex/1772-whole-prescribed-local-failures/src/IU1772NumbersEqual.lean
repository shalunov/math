import IU1772NumbersFix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem single_value (h : IsFunc X Y f) (u : pair x y ∈ f) (w : pair x z ∈ f) :
    y = z := by
  obtain ⟨_,_,one⟩ := h.2 _ (pair_mem_prod.mp (h.1 u)).1
  exact (one _ u).trans (one _ w).symm

theorem bernstein (W : Space M) (xm : X ∈ M) (ym : Y ∈ M)
    (a : Below M X Y) (b : Below M Y X) : EqualSize M X Y := by
  obtain ⟨f,fm,u⟩ := a
  obtain ⟨g,gm,w⟩ := b
  obtain ⟨S,sm,eq⟩ := fixed_point W xm ym fm gm
  let r := pairSep (fun x y => (x ∈ S ∧ pair x y ∈ f) ∨ (x ∉ S ∧ pair y x ∈ g)) X Y
  have v := (two fm gm).cons sm
  have rm : r ∈ M := relation W xm ym v _
    (((Test.mem Slot.new.up (parameter v 0).up.up).and
      (Test.edge W Slot.new.up Slot.new (parameter v 1).up.up)).or
      ((Test.mem Slot.new.up (parameter v 0).up.up).not.and
      (Test.edge W Slot.new Slot.new.up (parameter v 2).up.up)))
  have push {x y z} (h : x ∈ S) (p : pair x y ∈ f) (q : pair y z ∈ g) : z ∈ S := by
    refine (eq z).mpr ⟨(pair_mem_prod.mp (w.1.1 q)).2,?_⟩
    intro b _ m
    exact ⟨x,h,w.2 _ _ _ q m ▸ p⟩
  refine ⟨r,rm,⟨⟨rel_sub,?_⟩,?_⟩,?_⟩
  · intro x h
    by_cases k : x ∈ S
    · obtain ⟨y,l,o⟩ := u.1.2 _ h
      refine ⟨y,rel_pair.mpr ⟨h,(pair_mem_prod.mp (u.1.1 l)).2,.inl ⟨k,l⟩⟩,?_⟩
      intro z m
      rcases (rel_pair.mp m).2.2 with l|l
      · exact o _ l.2
      · exact (l.1 k).elim
    have r₁ : ¬ NextPart Y f g S x := fun m => k ((eq _).mpr ⟨h,m⟩)
    unfold NextPart at r₁
    obtain ⟨y,l,p⟩ := not_forall.mp r₁ |>.imp fun y m =>
      not_imp.mp m |>.imp_right fun q => (not_imp.mp q).1
    refine ⟨y,rel_pair.mpr ⟨h,l,.inr ⟨k,p⟩⟩,?_⟩
    intro z z₁
    rcases (rel_pair.mp z₁).2.2 with m|m
    · exact (k m.1).elim
    · exact w.2 _ _ _ m.2 p
  · intro i j y p q
    rcases (rel_pair.mp p).2.2 with h|h <;> rcases (rel_pair.mp q).2.2 with l|l
    · exact u.2 _ _ _ h.2 l.2
    · exact (l.1 (push h.1 h.2 l.2)).elim
    · exact (h.1 (push l.1 l.2 h.2)).elim
    · exact single_value w.1 h.2 l.2
  intro y k
  obtain ⟨x,m,_⟩ := w.1.2 _ k
  have a := (pair_mem_prod.mp (w.1.1 m)).2
  by_cases h : x ∈ S
  · obtain ⟨z,l,p⟩ := ((eq x).mp h).2 _ k m
    exact ⟨z,((eq z).mp l).1,rel_pair.mpr ⟨((eq z).mp l).1,k,.inl ⟨l,p⟩⟩⟩
  exact ⟨x,a,rel_pair.mpr ⟨a,k,.inr ⟨h,m⟩⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
