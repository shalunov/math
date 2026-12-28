import SiteValues
import SiteProducts

/-! Exact handoff to the public interpretation. No filter, preservation,
or forcing of the display is inferred from PrintedDisplays. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace ClosedSites.Model
open ZFSet Set Order IUActualGroundForcing MixedBV.Ground
open scoped Classical
variable {δ : Ordinal.{u}}
open MixedBV.Ground.Relative
variable {M N D L V S T E J r s : ZFSet.{u}}

variable {a : ZFSet.{u}} {A : Set δ.ToType}
  {Q : Type u} [Preorder Q] {Z : Stage Q} {b : GroundZF Z.M}
  {G : Set Z.forcing.Conditions} {g : Generic Z.forcing G}

/-- The still-needed instance of the ground forcing statement. -/
def Required (Z : Stage Q) (b : GroundZF Z.M) (G : Set Z.forcing.Conditions)
    (hd : D ∈ Z.M) (hv : V ∈ Z.M) (hj : J ∈ Z.M) : Prop :=
  ¬ Forbidden b Z.forcing G ∧ ∃ p ∈ G, Force Z.forcing p
    (triple (Code.old b Z.forcing hd) (Code.old b Z.forcing hv) (Code.old b Z.forcing hj))
    (displayCode (ground_space Z.forcing b))

/-- All internal minima in the conclusion have the public code, domain
and forcing interpretations, including the actual covering families. -/
def ReadMinima (Z : Stage Q) (b : GroundZF Z.M) {G : Set Z.forcing.Conditions}
    (g : Generic Z.forcing G) : Prop :=
  ∀ k r, r ∈ extension Z.forcing G → ∀ t, t ∈ extension Z.forcing G →
    Minimum (extension Z.forcing G) k r t →
    ∃ x y : Code Z.forcing, x.get G = r ∧ y.get G = t ∧ CodedMinimum b G k x y ∧
      Local g (atNames g b (readCodes x y y)) (minCode (ground_space Z.forcing b) k) ∧
      ∃ p ∈ G, Force Z.forcing p (Code.args x y) (minCode (ground_space Z.forcing b) k)

theorem read_minima (m : Semantics Z b g) : ReadMinima Z b g := by
  intro k r hr t ht h
  obtain ⟨x,rfl⟩ := code_exists hr
  obtain ⟨y,rfl⟩ := code_exists ht
  obtain ⟨c,l,f⟩ := m.minima k x y
  exact ⟨x,y,rfl,rfl,c.mp h,l.mpr h,f.mp h⟩

theorem at_filter (actual : Actual Z g) (m : Semantics Z b g)
    (hyp : Hyp Z.M (ord δ) L) (hv : V ∈ Z.M) (scale : Scale Z.M (ord δ) L V)
    (index : AlephBound Z.M L V a)
    (tab : Table Z.M (ord δ) L V (siteSet A) T E J)
    (req : Required Z b G hyp.index hv tab.selected.1) :
    let N := extension Z.forcing G
    Preserves Z.M N ∧ Scale N (ord δ) L V ∧ Table N (ord δ) L V (siteSet A) T E J ∧
    Display N (ord δ) V J ∧ ReadMinima Z b g ∧ Values N L V J A ∧
    spectrum N L V δ = accumulation A := by
  obtain ⟨pres,row,t,d⟩ := (m.target hyp.index hyp.bound hv scale tab).mpr req
  have bound := transfer_bound m.ground pres actual.ground hyp.bound index
  have H : Row (extension Z.forcing G) δ L V :=
    ⟨m.generic,actual.ground hyp.index,actual.ground hyp.bound,
      hyp.singular.1.1.1,actual.ground hv,row⟩
  have v := values H bound t d
  exact ⟨pres,row,t,d,read_minima m,v,spectrum_eq v⟩

end ClosedSites.Model
end
