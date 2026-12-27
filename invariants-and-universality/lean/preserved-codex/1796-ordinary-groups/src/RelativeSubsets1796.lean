import TopologySet1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def meetName (x y : W.{u}) := Internal.cut x (fun z => mem z y)
def over (y z : W.{u}) := ⨆ v : W.{u}, mem v y ⊓ mem z v
def unionName (x y : W.{u}) := Internal.cut x (over y)

def Available (G : Generic M C.{u}) :=
  ∀ x, Own M x → ∀ y, Own M y →
    Own M (meetName x y) ∧ Own M (unionName x y) ∧
    ∀ z, Own M z → (G.holds (over y z) ↔ ∃ v, Own M v ∧ In G v y ∧ In G z v)

theorem available : ∀ᶠ M in club, ∀ G : Generic M C.{u}, Available G := by
  have t (y z : W.{u}) := Truth.some fun v =>
    (Truth.atom (mem v y)).and (Truth.atom (mem z v))
  unfold Truth at t
  filter_upwards [IU1794.Extension.diagonal fun x : W.{u} => IU1794.Extension.diagonal
    fun y : W.{u} => (own (meetName x y)).and (own (unionName x y)),
    IU1794.Extension.diagonal fun y => IU1794.Extension.diagonal (t y)]
    with M o k G x hx y hy
  exact ⟨(o _ hx _ hy).1,(o _ hx _ hy).2,fun z hz => k _ hy _ hz G⟩

variable (l : Linked H m) (v : Available G)
include l v

theorem form_meet {X Y : SetObj.{u}} (hx : X ∈ extension H) (hy : Y ∈ extension H) :
    ∃ Z ∈ extension H, ∀ z : SetObj.{u}, z ∈ Z ↔ z ∈ X ∧ z ∈ Y := by
  have range := l.toChart.range l.code l.read l.faithful
  obtain ⟨x,xo,e⟩ := (range _).mp hx
  obtain ⟨y,yo,f⟩ := (range _).mp hy
  refine ⟨_,inside l (v _ xo _ yo).1,fun z => ?_⟩
  rw [PSet.Mem.congr_right e,PSet.Mem.congr_right f]
  exact cut_iff l xo (fun a => mem a y) (fun a => a ∈ read H y)
    (fun _ ha => (member l ha yo).symm) (fun _ _ r => PSet.Mem.congr_left r) z

theorem form_union {X Y : SetObj.{u}} (hx : X ∈ extension H) (hy : Y ∈ extension H) :
    ∃ Z ∈ extension H, ∀ z : SetObj.{u}, z ∈ Z ↔ z ∈ X ∧ ∃ t ∈ Y, z ∈ t := by
  have range := l.toChart.range l.code l.read l.faithful
  obtain ⟨x,xo,e⟩ := (range _).mp hx
  obtain ⟨y,yo,f⟩ := (range _).mp hy
  obtain ⟨_,hu,k⟩ := v _ xo _ yo
  let Q (z : SetObj.{u}) := ∃ t ∈ Y, z ∈ t
  have h (a) (ha : Own M a) : G.holds (over y a) ↔ Q (read H a) := by
    rw [k _ ha]
    constructor
    · rintro ⟨b,hb,s,t⟩
      exact ⟨_,(PSet.Mem.congr_right f).mpr ((member l hb yo).mpr s),(member l ha hb).mpr t⟩
    · rintro ⟨b,hb,s⟩
      obtain ⟨w,hw,t,u⟩ := as_name l yo ((PSet.Mem.congr_right f).mp hb)
      exact ⟨_,hw,t,(member l ha hw).mp ((PSet.Mem.congr_right u).mp s)⟩
  have c (a b : SetObj.{u}) (r : a.Equiv b) : Q a ↔ Q b :=
    exists_congr fun _ => and_congr_right fun _ => PSet.Mem.congr_left r
  refine ⟨_,inside l hu,fun z => ?_⟩
  rw [PSet.Mem.congr_right e]
  exact cut_iff l xo (over y) Q h c z

end IU1796.OrdinaryGroups
