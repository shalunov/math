import IU1772StackSequence
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem short_domain (W : Space M) (U : Space N) (inc : M ⊆ N)
    (hm : H ∈ M) (dm : D ∈ M) (hs : H ⊆ D) (dn : D ∈ n)
    (rm : r ∈ M) (dr : D ∈ r) (ns : NoShort M N n)
    (pm : p ∈ N) (k : IsFunc H r p) : p ∈ M := by
  let K := pairSep (fun i x => pair i x ∈ p ∨ i ∉ H ∧ x = D) D r
  have v := (two pm (inc hm)).cons (inc dm)
  have m : K ∈ N := relation U (inc dm) (inc rm) v _
    ((Test.edge U Slot.new.up Slot.new (parameter v 1).up.up).or
      ((Test.mem Slot.new.up (parameter v 2).up.up).not.and
        (Test.eq Slot.new (parameter v 0).up.up)))
  have f : IsFunc D r K := by
    refine ⟨rel_sub,?_⟩
    intro i hi
    by_cases t : i ∈ H
    · obtain ⟨x,u,b⟩ := k.2 i t
      exact ⟨x,rel_pair.mpr ⟨hi,(pair_mem_prod.mp (k.1 u)).2,.inl u⟩,
        fun y l => b _ ((rel_pair.mp l).2.2.resolve_right (fun a => a.1 t))⟩
    exact ⟨D,rel_pair.mpr ⟨hi,dr,.inr ⟨t,rfl⟩⟩,
      fun _ l => ((rel_pair.mp l).2.2.resolve_left
        (fun a => t (pair_mem_prod.mp (k.1 a)).1)).2⟩
  have a := inter_mem W (ns _ dn _ rm K m f) (W.prod hm rm)
  suffices p = K ∩ prod H r from this.symm ▸ a
  apply ZFSet.ext
  intro z
  rw [mem_inter]
  constructor
  · intro x
    refine ⟨?_,k.1 x⟩
    obtain ⟨i,u,y,b,rfl⟩ := mem_prod.mp (k.1 x)
    exact rel_pair.mpr ⟨hs u,b,.inl x⟩
  rintro ⟨u,b⟩
  obtain ⟨i,x,y,_,rfl⟩ := mem_prod.mp b
  exact (rel_pair.mp u).2.2.resolve_right (fun a => a.1 x)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
