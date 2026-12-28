import IU1772IndicesRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Indices
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

/-- Choice expressed by internal cardinal bounds. -/
def Indexing (M : ZFSet.{u}) := ∀ X ∈ M, Indexed M X

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem index_envelope (B : GroundZF M) (gen : Generic P G) (am : A ∈ M)
    (c : ClosedNames P.carrier A) (idx : Indexed (extension P G) A) :
    Indexed (extension P G) ((envelope B P am c).get G) := by
  let U := (envelope B P am c).get G
  have W := generic_space B gen
  have gm := filterSet_mem_extension P (B.basic.checkFragment P) gen
  have um := (envelope B P am c).mem G
  have eval (a) (ha : a ∈ A) : val P G a ∈ U :=
    (envelope_get B gen am c).mpr ⟨a,ha,rfl⟩
  have tr : Transitive U := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := (envelope_get B gen am c).mp hx
    obtain ⟨b,p,k,_,rfl⟩ := (mem_val P G _ _).mp hy
    exact eval _ (child c ha k)
  refine indexed_below W idx um (section_below W idx um (table_mem W idx.1 gm um)
    ⟨⟨rel_sub,?_⟩,?_⟩)
  · intro a ha
    exact ⟨_,table_exact W idx.1 gm um c tr eval ha,fun _ l => table_sound c tr l⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (envelope_get B gen am c).mp hx
  exact ⟨a,ha,table_exact W idx.1 gm um c tr eval ha⟩

theorem extension_indexing (B : GroundZF M) (gen : Generic P G) (ac : Indexing M)
    (om : O ∈ M) (o : Digits O) : Indexing (extension P G) := by
  intro X xm
  have W := generic_space B gen
  have inc := ground_subset_extension P (B.basic.checkFragment P) gen
  have inf := (omega W (inc om) o).1
  obtain ⟨a,am,hn,rfl⟩ := (mem_extension P G _).mp xm
  obtain ⟨A,m,k,c⟩ := (certified P B am).mpr hn
  have i := transfer_index W inc (self_index W (inc om) inf) inf (ac _ m)
  refine Indexed.sub W (index_envelope B gen m c i) xm ?_
  intro x hx
  obtain ⟨b,p,l,_,rfl⟩ := (mem_val P G _ _).mp hx
  exact (envelope_get B gen m c).mpr ⟨b,child c k l,rfl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Indices
end
