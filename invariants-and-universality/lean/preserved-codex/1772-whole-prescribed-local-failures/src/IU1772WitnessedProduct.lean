import IU1772WitnessedNew
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Witnessed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming Fusion.Crowns Fusion.Summits Fusion.Prescribed
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}
theorem uni_val_mixed_extension (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (z : CollectionZF M) (ac : Indexing M) (hv : V ∈ M)
    (scale : Scale M D L V) [Countable ↥M] :
    ∃ T E O, Digits O ∧ ∀ S ∈ M, S ⊆ D →
      ∃ J, ∃ j : Table M D L V S T E J,
      ∃ P : InternalForcing M, ¬ Forbidden B P Set.univ ∧
        (∀ p : P.Conditions, ∃ q : P.Conditions, P.le q p ∧ Force P q
          (triple (Code.old B P h.index) (Code.old B P hv) (Code.old B P j.selected.1))
          (displayCode (ground_space P B))) ∧
        ∃ G : Set P.Conditions, Generic P G ∧
          let N := extension P G
          M ⊆ N ∧ (∃ x ∈ N, x ∉ M) ∧
          (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e → ∃ x ∈ N, Sub x n ∧ x ∉ M) ∧
          Space N ∧ GroundBase N ∧ Indexing N ∧ CollectionZF N ∧ O ∈ N ∧
          (∀ x, OrdinalSet x → (x ∈ N ↔ x ∈ M)) ∧
          Preserves M N ∧ ¬ Forbidden B P G ∧ Singular N L ∧ Cof N L D ∧
          Scale N D L V ∧ Table N D L V S T E J ∧ Display N D V J ∧
          (∃ p ∈ G, Force P p
            (triple (Code.old B P h.index) (Code.old B P hv) (Code.old B P j.selected.1))
            (displayCode (ground_space P B))) ∧
          (∀ r ∈ N, Infinite N r → InfinitePart N D V J r {∅}) ∧
          (∀ r ∈ N, Singular N r → SingularPart N J r {∅}) := by
  obtain ⟨T,E,J,X,Y,d,O,_,o,_,_,_,_,_,_,_,u⟩ := Prescribed.uni_val_mixed B down h z ac hv scale
  refine ⟨T,E,O,o,?_⟩
  intro S sm s
  obtain ⟨J',j,_,_,_,b,top,_,_,q,v⟩ := u S sm s
  obtain ⟨safe,dense,atPoint⟩ := q inferInstance
  obtain ⟨G,g,_⟩ := atPoint ⟨_,top.1⟩
  obtain ⟨pr,bad,a,t,cf,_,_,ia,co,inc,W,base,om,ord,sg,ds,p,si,inf,sites,_⟩ := v G g
  have fresh (i) (hi : i ∈ D) (n t e) (l : Labels L V T E i n t e) :=
    new_subset d h inc W hi l (sites _ hi _ _ _ l).2.1 (sites _ hi _ _ _ l).2.2.1
  obtain ⟨i,hi,_⟩ := scale.1.2.2 _ (digits_sub o h.singular.1 (o.mem 0))
  obtain ⟨n,t₀,e,l⟩ := d.labels hi
  obtain ⟨x,xm,_,out⟩ := fresh i hi n t₀ e l
  exact ⟨J',j,b.forcing,safe,dense,G,g,inc,⟨x,xm,out⟩,fresh,W,base,ia,co,om,ord,
    pr,bad,sg,cf,a,t,ds,p,fun _ m u => (inf _ m u).1,si⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Witnessed
end
