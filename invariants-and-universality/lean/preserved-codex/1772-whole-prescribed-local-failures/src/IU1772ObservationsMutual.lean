import IU1772ObservationsFoot
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Keys (e t f : ZFSet.{u}) := domainOf e (letters t) f
def Outline (t e J v f : ZFSet.{u}) := footprint t J v (Keys e t f)
def Narrow (t f : ZFSet.{u}) := ∀ j x z, pair j (pair x z) ∈ f → x = t ∨ x ∈ z
def Mutual (v b f w c g : ZFSet.{u}) :=
  (∀ x ∈ v, x ∈ w → ∀ y ∈ v, y ∈ w → (pair x y ∈ b ↔ pair x y ∈ c)) ∧
  ∀ j, PlanMarks.Uses f j → PlanMarks.Uses g j → ∀ z ∈ v, z ∈ w →
    ∀ x, pair j (pair x z) ∈ f ↔ pair j (pair x z) ∈ g

theorem key (sf : f ⊆ entries e t) (h : PlanMarks.Uses f j) : j ∈ Keys e t f := by
  obtain ⟨a,l⟩ := h
  obtain ⟨x,y⟩ := pair_mem_prod.mp (sf l)
  unfold Keys domainOf
  exact mem_sep.mpr ⟨x,a,y,l⟩

theorem agreement (o : OrdinalSet t) (kt : k ∈ t)
    (sv : v ⊆ t) (sf : f ⊆ entries e t) (sg : g ⊆ entries e t)
    (nf : Narrow t f) (ng : Narrow t g) (jb : Keys e t f ⊆ A) (inj : Injects A t J)
    (cm : ∀ x ∈ Outline t e J v f, x ∈ Outline t e J w g → x ∈ k)
    (agree : b ∩ payload (prod t t) (edgeCuts t) k = c ∩ payload (prod t t) (edgeCuts t) k)
    (same : f ∩ payload (entries e t) (markCuts t e A J) k =
            g ∩ payload (entries e t) (markCuts t e A J) k) :
    Mutual v b f w c g := by
  have common {x} (a : x ∈ v) (b : x ∈ w) : x ∈ k :=
    cm _ (mem_union.mpr (.inl a)) (mem_union.mpr (.inl b))
  constructor
  · intro x a p y d q
    have xy := pair_mem_prod.mpr ⟨sv a,sv d⟩
    have l : pair x y ∈ payload (prod t t) (edgeCuts t) k :=
      payload_iff.mpr ⟨xy,rel_pair.mpr ⟨kt,xy,field_pair.mpr ⟨common a p,common d q⟩⟩⟩
    rw [← @and_iff_left _ (pair x y ∈ b) l,← mem_inter,agree,mem_inter,and_iff_left l]
  intro j jf jg z u r x
  have m := key sf jf
  have s := key sg jg
  obtain ⟨l,h,_⟩ := inj.1.2 j (jb m)
  have lt := (pair_mem_prod.mp (inj.1.1 h)).2
  have lk := cm _ (mem_union.mpr (.inr (collect_iff.mpr ⟨lt,_,m,h⟩)))
    (mem_union.mpr (.inr (collect_iff.mpr ⟨lt,_,s,h⟩)))
  have zk := common u r
  have inside {F} (sub : F ⊆ entries e t) (n : Narrow t F) (a : pair j (pair x z) ∈ F) :
      pair j (pair x z) ∈ payload (entries e t) (markCuts t e A J) k :=
    payload_iff.mpr ⟨sub a,rel_pair.mpr ⟨kt,sub a,field_pair.mpr ⟨jb m,⟨l,lk,h⟩,
      field_pair.mpr ⟨(n _ _ _ a).imp_right (fun y => o.2.1 _ kt _ zk _ y),zk⟩⟩⟩⟩
  exact ⟨fun a => (mem_inter.mp (same ▸ mem_inter.mpr ⟨a,inside sf nf a⟩ :
      pair j (pair x z) ∈ g ∩ payload (entries e t) (markCuts t e A J) k)).1,
    fun a => (mem_inter.mp (same.symm ▸ mem_inter.mpr ⟨a,inside sg ng a⟩ :
      pair j (pair x z) ∈ f ∩ payload (entries e t) (markCuts t e A J) k)).1⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
