import IU1772RoutesLeaf
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


variable {B B' Z' : Set ZFSet.{u}}
variable {R₁ R₂ : ZFSet.{u} → ZFSet.{u} → Prop}

def Joined (B : Set ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) (x y : ZFSet.{u}) :=
  x ∈ B ∧ y ∈ B ∧ ∀ P : ZFSet.{u} → Prop, P x →
    (∀ i ∈ B, ∀ j ∈ B, P i → R i j → P j) → P y

theorem self (h : x ∈ B) : Joined B R₁ x x := ⟨h,h,fun _ k _ => k⟩

theorem edge (h : x ∈ B) (k : y ∈ B) (e : R₁ x y) : Joined B R₁ x y :=
  ⟨h,k,fun _ t s => s x h y k t e⟩

theorem chain (p : Joined B R₁ x y) (q : Joined B R₁ y z) : Joined B R₁ x z :=
  ⟨p.1,q.2.1,fun P h s => q.2.2 P (p.2.2 P h s) s⟩

theorem reversed (rev : ∀ i j, R₁ i j → R₁ j i) (p : Joined B R₁ x y) :
    Joined B R₁ y x := by
  refine ⟨p.2.1,p.1,?_⟩
  intro P h s
  by_contra no
  exact p.2.2 (fun i => ¬ P i) no (fun i hi j hj n e k => n (s j hj i hi k (rev i j e))) h

theorem enlarge (p : Joined B R₁ x y) (s : B ⊆ B') : Joined B' R₁ x y :=
  ⟨s p.1,s p.2.1,fun P h k => p.2.2 P h (fun i hi j hj => k i (s hi) j (s hj))⟩

theorem finite_support (p : Joined B R₁ x y) :
    ∃ V : Set ZFSet.{u}, V.Finite ∧ V ⊆ B ∧ Joined V R₁ x y := by
  refine p.2.2 (fun z => ∃ V : Set ZFSet.{u}, V.Finite ∧ V ⊆ B ∧ Joined V R₁ x z)
    ⟨_,Set.finite_singleton x,Set.singleton_subset_iff.mpr p.1,self (Set.mem_singleton x)⟩ ?_
  rintro i _ j hj ⟨V,t,s,q⟩ e
  have sub : V ⊆ insert j V := Set.subset_insert _ _
  exact ⟨_,t.insert j,Set.insert_subset hj s,
    chain (enlarge q sub) (edge (sub q.2.1) (Set.mem_insert j V) e)⟩

theorem erase (p : Joined B R₁ x y) (hx : x ≠ z) (hy : y ≠ z)
    (rev : ∀ i j, R₁ i j → R₁ j i)
    (leaf : ∀ a ∈ B, ∀ b ∈ B, R₁ z a → R₁ z b → a = b) :
    Joined (B \ {z}) R₁ x y := by
  refine ⟨⟨p.1,hx⟩,⟨p.2.1,hy⟩,?_⟩
  intro P start step
  let Q (i : ZFSet.{u}) := (i ≠ z → P i) ∧ (i = z → ∀ j ∈ B, R₁ z j → P j)
  refine (p.2.2 Q ⟨fun _ => start,fun e => (hx e).elim⟩ ?_).1 hy
  intro i hi j hj h k
  constructor
  · intro n
    by_cases l : i = z
    · exact h.2 l _ hj (l ▸ k)
    exact step _ ⟨hi,l⟩ _ ⟨hj,n⟩ (h.1 l) k
  rintro rfl b hb e
  by_cases l : i = j
  · exact h.2 l _ hb e
  exact leaf _ hi _ hb (rev _ _ k) e ▸ h.1 l
end MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
end
