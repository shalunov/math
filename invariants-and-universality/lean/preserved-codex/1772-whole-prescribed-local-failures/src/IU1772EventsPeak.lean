import IU1772EventsArrows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Events
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


structure Tree (N r O t k Y Z I : ZFSet.{u}) : Prop extends Stock N r O t k Y Z where
  im : I ∈ N
  inj : Injects (pool O r t Y Z) r I

theorem tree (d : PaletteBound.Cut N r O t k) : ∃ Y Z I, Tree N r O t k Y Z I := by
  obtain ⟨Y,Z,c⟩ := stock d
  obtain ⟨_,I,m,i⟩ := pool_fits c
  exact ⟨_,_,_,c,m,i⟩

theorem parent_key (h : Arrow N r k I x (pack j q m z)) : pair x q ∈ I := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,l⟩ := h
  exact (rows_iff.mp l).2.2.2.2.2.1

theorem only_parent (d : Tree N r O t k Y Z I)
    (h : Arrow N r k I x z) (g : Arrow N r k I y z) : x = y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := id h
  exact d.inj.2 _ _ _ (parent_key h) (parent_key g)

def Level (x n : ZFSet.{u}) := ∃ p m s, x = pack n p m s

theorem level_one (a : Level x n) (b : Level x j) : n = j := by
  obtain ⟨_,_,_,rfl⟩ := a
  obtain ⟨_,_,_,e⟩ := b
  exact (pair_inj.mp (pair_inj.mp e).1).1

theorem climbed (a : Level x n) (b : Level y j) (h : Arrow N r k I x y) : Step n j := by
  obtain ⟨_,_,_,rfl⟩ := a
  obtain ⟨_,_,_,rfl⟩ := b
  exact (arrow_read h).1

theorem peak {T : Set ZFSet.{u}} (o : OrdinalSet O) (f : T.Finite)
    (h : ∀ x ∈ T, ∃ n ∈ O, Level x n) (a : T.Nonempty) :
    ∃ x ∈ T, ∃ n ∈ O, Level x n ∧ ∀ y ∈ T, ∀ j, Level y j → n ∉ j := by
  classical
  induction T, f using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty a).elim
  | @insert x T _ _ ih =>
    obtain ⟨n,no,l⟩ := h x (Set.mem_insert x T)
    by_cases g : T.Nonempty
    · obtain ⟨y,b,j,jo,v,w⟩ := ih (fun _ t => h _ (Set.mem_insert_of_mem _ t)) g
      by_cases e : j ∈ n
      · refine ⟨x,Set.mem_insert _ _,n,no,l,?_⟩
        rintro z (rfl|zT) k u q
        · have eq := level_one l u
          subst k
          exact mem_asymm q q
        obtain ⟨b,bo,s⟩ := h z (Set.mem_insert_of_mem _ zT)
        exact w z zT k u (o.2.1 _ (level_one s u ▸ bo) _ q _ e)
      refine ⟨y,Set.mem_insert_of_mem _ b,j,jo,v,?_⟩
      rintro z (rfl|zT) k u
      · exact level_one l u ▸ e
      exact w _ zT _ u
    refine ⟨x,Set.mem_insert _ _,n,no,l,?_⟩
    rintro z (rfl|zT) k u q
    · have eq := level_one l u
      subst k
      exact mem_asymm q q
    exact g ⟨_,zT⟩

theorem forest_acyclic (d : Tree N r O t k Y Z I) :
    Acyclic N (pool O r t Y Z) (forest N r O t k Y Z I) := by
  apply acyclic_of
  intro T f sub a
  have h : ∀ x ∈ T, ∃ n ∈ O, Level x n := by
    intro x u
    obtain ⟨n,no,p,_,m,_,s,_,e⟩ := pool_view (sub u)
    exact ⟨n,no,p,m,s,e⟩
  obtain ⟨x,xt,n,_,l,w⟩ := peak d.digits.1 f h a
  have rev (y) (b : y ∈ T) (e : pair x y ∈ forest N r O t k Y Z I) :
      Arrow N r k I y x := by
    obtain ⟨j,_,u⟩ := h _ b
    exact (rel_pair.mp e).2.2.resolve_left fun p => w _ b _ u (climbed l u p).1
  exact ⟨_,xt,fun _ b _ c e g => only_parent d (rev _ b e) (rev _ c g)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Events
end
