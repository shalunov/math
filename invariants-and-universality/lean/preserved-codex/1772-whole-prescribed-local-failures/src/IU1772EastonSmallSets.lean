import IU1772EastonLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def SequenceAgreement (M Z N n : ZFSet.{u}) :=
  ∀ I ∈ n, ∀ Y ∈ M, ∀ f, IsFunc I Y f → (f ∈ Z ↔ f ∈ N)

theorem small_sets (W : Space M) (V : Space N) (T₁ : Space Z)
    (mn : M ⊆ N) (mz : M ⊆ Z) (agr : SequenceAgreement M Z N n)
    (nm : n ∈ M) (dn : D ∈ n) (hi : i ∈ D) (xm : X ∈ M)
    (sm : SmallIn M n X) (yn : Y ∈ N) (sub : Y ⊆ X) : Y ∈ Z := by
  obtain ⟨r,rn,_,g,gm,f⟩ := sm
  have rm := W.down nm rn
  have dm := W.down nm dn
  have im := W.down dm hi
  have bm := W.double dm im
  let U := ZFSet.sep (fun j => ∃ x ∈ Y, pair x j ∈ g) r
  have a := two yn (mn gm)
  have um : U ∈ N := by
    obtain ⟨u,m,k⟩ := select V (mn rm) a (Test.someIn V (parameter a 0)
      (Test.edge V Slot.new input.up (parameter a 1).up))
    have e : u = U := by
      apply ZFSet.ext
      intro x
      unfold U
      rw [k x,mem_sep]
      rfl
    exact e ▸ m
  let F := pairSep (fun j y => j ∈ U ∧ y = D ∨ j ∉ U ∧ y = i) r {D,i}
  have v := (two um (mn dm)).cons (mn im)
  have fm : F ∈ N := relation V (mn rm) (mn bm) v _
    (((Test.mem Slot.new.up (parameter v 1).up.up).and
      (Test.eq Slot.new (parameter v 2).up.up)).or
     ((Test.mem Slot.new.up (parameter v 1).up.up).not.and
      (Test.eq Slot.new (parameter v 0).up.up)))
  have fn : IsFunc r {D,i} F := by
    refine ⟨rel_sub,?_⟩
    intro j h
    by_cases k : j ∈ U
    · exact ⟨D,rel_pair.mpr ⟨h,mem_insert _ _,.inl ⟨k,rfl⟩⟩,fun _ l =>
        ((rel_pair.mp l).2.2.resolve_right (fun c => c.1 k)).2⟩
    exact ⟨i,rel_pair.mpr ⟨h,mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)),.inr ⟨k,rfl⟩⟩,
      fun _ l => ((rel_pair.mp l).2.2.resolve_left (fun c => k c.1)).2⟩
  have b := ((two ((agr _ rn _ bm _ fn).mpr fm) (mz dm)).cons (mz gm)).cons (mz rm)
  obtain ⟨A,m,k⟩ := select T₁ (mz xm) b (Test.someIn T₁ (parameter b 0)
    ((Test.edge T₁ input.up Slot.new (parameter b 1).up).and
      (Test.edge T₁ Slot.new (parameter b 3).up (parameter b 2).up)))
  suffices A = Y from this ▸ m
  apply ZFSet.ext
  intro x
  rw [k x]
  change (_ ∧ ∃ j ∈ r, pair x j ∈ g ∧ pair j D ∈ F) ↔ _
  constructor
  · rintro ⟨_,j,_,l,u⟩
    have ju := ((rel_pair.mp u).2.2.resolve_right (fun q => mem_irrefl i (q.2 ▸ hi))).1
    obtain ⟨w,h,p⟩ := (mem_sep.mp ju).2
    exact f.2 _ _ _ p l ▸ h
  intro y
  obtain ⟨j,l,_⟩ := f.1.2 _ (sub y)
  have jr := (pair_mem_prod.mp (f.1.1 l)).2
  exact ⟨sub y,j,jr,l,rel_pair.mpr
    ⟨jr,mem_insert _ _,.inl ⟨mem_sep.mpr ⟨jr,x,y,l⟩,rfl⟩⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
