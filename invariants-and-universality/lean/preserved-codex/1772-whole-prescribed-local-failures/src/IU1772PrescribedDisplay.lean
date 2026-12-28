import IU1772SummitsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prescribed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming Fusion.Crowns Fusion.Summits
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}
theorem uni_val_mixed_display (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (z : CollectionZF M) (ac : Indexing M) (hv : V ∈ M) (scale : Scale M D L V) :
    ∃ T E J X Y, ∃ d₀ : Data M D L V T E J X Y,
      ∃ O, ∃ om : O ∈ M, ∃ o : Digits O, O ⊆ L ∧
      ∃ A ∈ M, (∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A) ∧
      ∃ Ξ, Pow M (prod L (prod L L)) Ξ ∧ Indexed M (SiteFamily.pool X Y Ξ) ∧
      ∀ S ∈ M, S ⊆ D → ∃ J', ∃ j : Table M D L V S T E J',
        ∃ F ∈ M,
          let Θ := SiteFamily.pool X Y Ξ
          let U := reservoir X Y
          let A₀ := Data.choices M D L V T E X Y
          let R₀ := Data.ordering M D L V T E X Y
          let ρ := rangeSet D U Θ
          let c := domain M D U A₀ S F Θ
          let r := order M D U R₀ S F Θ
          Family d₀.space (StationCode.code d₀.space om o) (D \ S) L V T E U A₀ R₀ O A F ∧
          ∃ b : Bank M D ρ c r,
            let P := b.forcing
            Greatest P (initialGraph D ρ S) ∧
            (∀ x, x ∈ P.carrier ↔ Valid M D ρ c x) ∧
            (∀ x y, pair x y ∈ P.orderCode ↔ Valid M D ρ c x ∧ Valid M D ρ c y ∧ Point D ρ r x y) ∧
            ∀ G : Set P.Conditions, Generic P G →
              let N := extension P G
              Preserves M N ∧ ¬ Forbidden B P G ∧ Scale N D L V ∧ Table N D L V S T E J' ∧
              Cof N L D ∧ ArithmeticPart N D V ∧ SingularLaw N ∧ Indexing N ∧ CollectionZF N ∧
              M ⊆ N ∧ Space N ∧ Display N D V J' ∧
              (∃ p ∈ G, Force P p
                (triple (Code.old B P h.index) (Code.old B P hv) (Code.old B P j.selected.1))
                (displayCode (ground_space P B))) ∧
              (∀ r ∈ N, Singular N r → SingularPart N J' r {∅}) ∧
              (∀ r ∈ N, Infinite N r → InfinitePart N D V J' r {∅} ∧
                ((∃ H ∈ N, Universal N r H) ↔ r ∉ J')) ∧
              (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e →
                Next N n t ∧ Next N t e ∧ Spectrum N n t e) ∧
              (∀ r ∈ N, Infinite N r → ¬ RangeAt D V r →
                ∃ s ∈ M, Next M r s ∧ Regular N s ∧ Next N r s ∧ PowerSize N r s) := by

  obtain ⟨T,E,J,X,Y,d₀,O,om,o,l,A,am,lang,Ξ,sr,ix,u⟩ := prescribed_forests B down h z ac hv scale
  refine ⟨T,E,J,X,Y,d₀,O,om,o,l,A,am,lang,Ξ,sr,ix,?_⟩
  intro S sm s
  obtain ⟨J',j,F,fm,f,b,top,r,k,p⟩ := u S sm s
  refine ⟨J',j,F,fm,f,b,top,r,k,?_⟩
  intro G g N
  obtain ⟨pr,bad,a,t,cf,pow,sch,ia,co,ord,loc,w⟩ := p _ g
  have inc := ground_subset_extension b.forcing (B.basic.checkFragment b.forcing) g
  have dm := inc h.index
  have W := generic_space B g
  have sgpart (ρ) (rm : ρ ∈ N) (sg : Singular N ρ) : SingularPart N J' ρ {∅} := by
    obtain ⟨m,done,low,v⟩ := ord _ rm sg
    by_cases e : Fixed N ρ ∨ CofSelected J' ρ
    · exact done e
    have d := limit_base B z h om o g pr ia sch rm sg
    have sq := squares B z h om o g pr rm
    have succ := PaletteBound.successors B z h om o pr rm sg pow
    obtain ⟨t₀,k₀,U₀,I₀,c⟩ := Canopy.atlas d sq succ dm h.cf.1 a t.tau pow
      (fun _ rm inf => (loc _ rm inf).2) (fun v => e (.inl v)) (fun v => e (.inr v))
    obtain ⟨s,sm,k,l,_,j,u⟩ := v
    exact ⟨_,sm,k,d.strong,l,m,j,fun _ => Summits.positive c,u,low⟩
  have show_all : Display N D V J' :=
    ⟨_,singleton_mem W (empty_mem W dm),Localmin.unit,
      fun r rm => ⟨fun inf => (loc r rm inf).1,sgpart r rm⟩⟩
  have crit := (target_iff B g h.index h.bound hv scale j).mp ⟨pr,a,t,show_all⟩
  exact ⟨pr,bad,a,t,cf,pow,sch,ia,co,inc,W,show_all,crit.2,sgpart,loc,w⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prescribed
end
