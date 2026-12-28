import IU1772ContinuumHeight
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem old_subsets (W : Space M) (V : Space N) (sub : M ⊆ N) (q : NoShort M N n)
    (nm : n ∈ M) (dn : D ∈ n) (hi : i ∈ D) (rn : r ∈ n) (ym : Y ∈ N) (s : Y ⊆ r) :
    Y ∈ M := by
  have dm := W.down nm dn
  have im := W.down dm hi
  have rm := W.down nm rn
  have bm := W.double dm im
  let B := ({D,i} : ZFSet.{u})
  let F := pairSep (fun x y => x ∈ Y ∧ y = D ∨ x ∉ Y ∧ y = i) r B
  have v := (two ym (sub dm)).cons (sub im)
  have fm : F ∈ N := relation V (sub rm) (sub bm) v _
    (((Test.mem Slot.new.up (parameter v 1).up.up).and
      (Test.eq Slot.new (parameter v 2).up.up)).or
     ((Test.mem Slot.new.up (parameter v 1).up.up).not.and
      (Test.eq Slot.new (parameter v 0).up.up)))
  have f : IsFunc r B F := by
    refine ⟨rel_sub,?_⟩
    intro x h
    by_cases k : x ∈ Y
    · refine ⟨D,rel_pair.mpr ⟨h,mem_insert _ _,.inl ⟨k,rfl⟩⟩,?_⟩
      intro z l
      exact ((rel_pair.mp l).2.2.resolve_right (fun j => j.1 k)).2
    refine ⟨i,rel_pair.mpr ⟨h,mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)),.inr ⟨k,rfl⟩⟩,?_⟩
    intro z l
    exact ((rel_pair.mp l).2.2.resolve_left (fun j => k j.1)).2
  have b := two (q r rn _ bm _ fm f) dm
  obtain ⟨Z,m,k⟩ := select W rm b (Test.edge W input (parameter b 1) (parameter b 0))
  suffices Z = Y from this ▸ m
  ext x
  rw [k x]
  change (_ ∧ pair x D ∈ F) ↔ _
  refine ⟨fun h => ?_,fun h => ⟨s h,rel_pair.mpr ⟨s h,mem_insert _ _,.inl ⟨h,rfl⟩⟩⟩⟩
  rcases (rel_pair.mp h.2).2.2 with a|a
  · exact a.1
  have l := a.2
  subst D
  exact (mem_asymm hi hi).elim

theorem same_power (W : Space M) (V : Space N) (sub : M ⊆ N) (q : NoShort M N n)
    (nm : n ∈ M) (dn : D ∈ n) (hi : i ∈ D) (rn : r ∈ n) (a : PowerSize M r s) :
    PowerSize N r s := by
  obtain ⟨A,m,k,f,fm,p⟩ := a
  refine ⟨A,sub m,?_,_,sub fm,p⟩
  intro y l
  exact ⟨fun z => (k y (W.down m z)).mp z,fun z =>
    (k y (old_subsets W V sub q nm dn hi rn l (fun _ h => z _ h))).mpr z⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
end
