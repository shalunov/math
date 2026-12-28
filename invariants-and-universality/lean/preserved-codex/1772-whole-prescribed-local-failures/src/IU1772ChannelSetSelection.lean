import IU1772ChannelSetMenu
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem choose_fibers (W : Space M) (dm : D ∈ M) (iy : Indexed M Y)
    (pw : Pow M U Y) (um : U ∈ M) {v} (hv : Params M v)
    (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (defn : Test (root M v).more.more (fun w => r w.2.1 w.1))
    (all : ∀ x ∈ D, ∃ Z ∈ M, Z ⊆ U ∧ r x Z) :
    ∃ S ∈ M, S ⊆ prod D U ∧ ∀ x ∈ D, ∃ Z ∈ M, Z = fiber U S x ∧ r x Z := by
  have rm := relation W dm iy.1 hv r defn
  have a : ∀ x ∈ D, ∃ y ∈ Y, pair x y ∈ pairSep r D Y := by
    intro x h
    obtain ⟨Z,m,s,p⟩ := all x h
    have k := (pw.2 _).mpr ⟨m,s⟩
    exact ⟨Z,k,rel_pair.mpr ⟨h,k,p⟩⟩
  obtain ⟨f,fm,g,b⟩ := selected_fn W dm iy rm a
  let q (x z : ZFSet.{u}) := ∃ y ∈ Y, pair x y ∈ f ∧ z ∈ y
  have m := two fm iy.1
  have l := relation W dm um m q (Test.someIn W (parameter m 1).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter m 0).up.up.up).and
      (Test.mem Slot.new.up Slot.new)))
  refine ⟨_,l,rel_sub,?_⟩
  intro x h
  obtain ⟨y,e,unique⟩ := g.2 x h
  have k := (pair_mem_prod.mp (g.1 e)).2
  obtain ⟨ym,ss⟩ := (pw.2 _).mp k
  refine ⟨y,ym,?_,(rel_pair.mp (b x y e)).2.2⟩
  apply ZFSet.ext
  intro z
  rw [fiber_iff,rel_pair]
  constructor
  · exact fun u => ⟨ss u,h,ss u,y,k,e,u⟩
  rintro ⟨_,_,_,w,_,r,s⟩
  exact unique _ r ▸ s
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end
