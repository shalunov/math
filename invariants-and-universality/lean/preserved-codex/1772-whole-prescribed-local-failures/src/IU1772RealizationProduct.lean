import IU1772RealizationSites
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem realized_sites (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (z : CollectionZF M) (hv : V ∈ M) (scale : Scale M D L V) :
    ∃ T E J X Y, ∃ d₀ : Data M D L V T E J X Y,
      ∃ O, ∃ om : O ∈ M, ∃ o : Digits O, O ⊆ L ∧
      ∃ A ∈ M, (∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A) ∧
      ∃ Ξ, Pow M (prod L (prod L L)) Ξ ∧ Indexed M (SiteFamily.pool X Y Ξ) ∧
      ∀ S ∈ M, S ⊆ D → ∃ J', Table M D L V S T E J' ∧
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
            (∀ H, ∀ hh : H ∈ M, ∀ hs : H ⊆ D,
              Nonempty (Node P ≃o Node (b.left hh hs) × Node (b.right hh)) ∧
              ∀ G : Set P.Conditions, Generic P G → Generic (b.left hh hs) (b.project hh hs '' G)) ∧
            ∀ i, ∀ hi : i ∈ D, ∀ n t e, Labels L V T E i n t e →
              ∀ hn : n ∈ M, ∀ ht : t ∈ M, ∀ Y', ∀ hy : Pow M (prod t t) Y',
                let P₀ := d₀.bank.site hi
                let Q₀ := firstOrder d₀.space hn ht hy
                let A₀ := together d₀.space P₀ Q₀
                let A₁ := fixed (e := e) d₀ hi hn ht hy ∅
                let From := Anchored d₀.space (StationCode.code d₀.space om o) L P₀.carrier
                  P₀.orderCode A₀.carrier O A n t (bundle A₁) A₀.orderCode
                  (host M t A₀.carrier) (trimTable M P₀.carrier n t e) e
                (i ∈ S → MixedBank.Projects b hi D P₀ ∧ Fits M e (P₀).carrier ∧ ClosedAt P₀ n ∧
                  ChainCondition P₀ e ∧
                  ∀ G : Set b.forcing.Conditions, Generic b.forcing G →
                    let Gp := MixedBank.projection b hi P₀ D G
                    let N := extension P₀ Gp
                    Preserves M N ∧ ¬ Forbidden B P₀ Gp ∧ Law N n t e ∧ SingularLaw N ∧ Next N n t ∧ Next N t e) ∧
                (i ∉ S → ∃ B₀ Ω R Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
                  let Q := Prefix.stage d d.em
                  From B₀ Ω R ∧ MixedBank.Projects b hi i Q ∧ Fits M e Q.carrier ∧ ClosedAt Q n ∧
                  ChainCondition Q e ∧
                  ∃ U : Code Q, ∀ G : Set b.forcing.Conditions, Generic b.forcing G →
                    let Gq := MixedBank.projection b hi Q i G
                    let N := extension Q Gq
                    Universal N t (U.get Gq) ∧ Minimum N .unrestricted t {∅} ∧
                    Law N n t e ∧ SingularLaw N ∧ NoShort M N n ∧ Regular N n ∧ Regular N e ∧ OldClub M N e ∧
                    (Preserves M N ↔ ¬ Below N t n) ∧ ((¬ Forbidden B Q Gq) ↔ ¬ Below N t n)) := by
  obtain ⟨T,E,J,X,Y,d₀,O,om,o,l,A,am,lang,Ξ,sr,ix,u⟩ := mixed_product B down h z hv scale
  refine ⟨T,E,J,X,Y,d₀,O,om,o,l,A,am,lang,Ξ,sr,ix,?_⟩
  intro S sm s
  obtain ⟨J',j,F,fm,f,b,top,r,k,v,_⟩ := u S sm s
  refine ⟨J',j,F,fm,f,b,top,r,k,v,?_⟩
  intro i hi n t e lbl hn ht Y' hy
  exact site_results d₀ B om o am hi lbl hn ht hy l lang h z b sr f
end MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
end
