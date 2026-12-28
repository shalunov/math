import IU1772RoutesTiny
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

theorem finite_code (W : Space N) (om : O ∈ N) (o : Digits O) (xm : X ∈ N)
    (h : B.Finite) (s : B ⊆ el X) :
    ∃ T ∈ N, el T = B ∧ ∃ n ∈ N, FiniteOrdinal n ∧ EqualSize N T n := by
  induction B, h using Set.Finite.induction_on with
  | empty =>
    have m := empty_mem W xm
    refine ⟨∅,m,?_,_,m,digit_finite o 0,_,m,⟨⟨fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩,fun _ _ _ h => (notMem_empty _ h).elim⟩,
      fun _ h => (notMem_empty _ h).elim⟩
    ext x
    exact iff_of_false (notMem_empty _) id
  | @insert x A out _ ih =>
    obtain ⟨T,tm,rfl,n,nm,fin,q⟩ := ih (fun _ k => s (Set.mem_insert_of_mem _ k))
    obtain ⟨i,rfl⟩ := finite_digit fin
    have m := W.down xm (show x ∈ X from s (Set.mem_insert _ _))
    exact ⟨_,insert_mem W m tm,Set.ext fun _ => mem_insert_iff,
      _,W.down om (o.mem (i+1)),digit_finite o (i+1),
      insert_equal W m nm out (fun h => mem_asymm h h) q⟩

def Leaves (X D : ZFSet.{u}) :=
  ∀ B : Set ZFSet.{u}, B.Finite → B ⊆ el X → B.Nonempty →
    ∃ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, pair x y ∈ D → pair x z ∈ D → y = z

theorem leaves (W : Space N) (om : O ∈ N) (o : Digits O) (xm : X ∈ N)
    (a : Acyclic N X D) : Leaves X D := by
  intro B h s ne
  obtain ⟨T,tm,rfl,sz⟩ := finite_code W om o xm h s
  obtain ⟨x,k⟩ := ne
  exact a _ tm (fun _ w => s w) ⟨x,k,rfl⟩ sz

theorem acyclic_of (p : Leaves X D) : Acyclic N X D := by
  rintro T _ s ⟨x,h,_⟩ k
  exact p (el T) (small_finite k) (fun _ w => s _ w) ⟨x,h⟩

theorem finite_induction {P : Set ZFSet.{u} → Prop} (h : B.Finite)
    (step : ∀ U, Set.Finite U → (∀ V, V ⊂ U → P V) → P U) : P B := by
  classical
  rw [← h.coe_toFinset]
  refine Finset.strongInductionOn (p := fun T => P (T : Set ZFSet.{u})) h.toFinset ?_
  exact fun T ih => step _ T.finite_toSet (fun V k => by
    have p := T.finite_toSet.subset k.1
    have w : (p.toFinset : Set ZFSet.{u}) ⊂ ↑T := by rwa [p.coe_toFinset]
    simpa only [p.coe_toFinset] using ih _ (Finset.coe_ssubset.mp w))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
end
