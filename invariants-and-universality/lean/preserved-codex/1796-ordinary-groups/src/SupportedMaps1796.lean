import SetContinuity1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def trimmed (A D : WTests.{u}) (F : W.{u}) :=
  restrictGraph A.carrier D.carrier F

def Supported (M : Hull.{u}) :=
  ∀ A : WTests.{u}, Own M A → ∀ D : WTests.{u}, Own M D → ∀ F, Own M F → Own M (trimmed A D F)

theorem supported : ∀ᶠ M in club, Supported M :=
  IU1794.Extension.diagonal fun A => IU1794.Extension.diagonal fun D =>
    IU1794.Extension.diagonal fun F => own (trimmed A D F)

def Codes (f : Points G a →* Points G d) (F : W.{u}) :=
  Own M F ∧ ∀ x y, In G (pair x.raw y.raw) F ↔ f x = y

variable (l : Linked H m)
include l

theorem at_pair {F : W.{u}} (o : Own M F) (x : Points G a) (y : Points G d) :
    pairSet (pt H x) (pt H y) ∈ read H F ↔ In G (pair x.raw y.raw) F :=
  (PSet.Mem.congr_left (l.toChart.pair x.owned y.owned)).symm.trans
    (member l (m.laws.pairs _ x.owned _ y.owned) o)

theorem trimmed_iff {F : W.{u}} (a : Local M A) (d : Local M D) (o : Own M F)
    (h : Own M (trimmed A D F)) (z : SetObj.{u}) :
    z ∈ read H (trimmed A D F) ↔
      z ∈ read H (Internal.product A.carrier D.carrier) ∧ z ∈ read H F := by
  have p := (m.laws.prod _ a.car _ d.car).1
  have e (x) (hx : Own M x) :
      read H x ∈ read H (trimmed A D F) ↔
        read H x ∈ read H (Internal.product A.carrier D.carrier) ∧ read H x ∈ read H F := by
    rw [member l hx h,member l hx p,member l hx o,In,trimmed,mem_restrict,G.inf]
  by_cases h' : z ∈ extension H
  · obtain ⟨x,hx,t⟩ := (l.toChart.range l.code l.read l.faithful z).mp h'
    simp only [PSet.Mem.congr_left t,e x hx]
  · exact iff_of_false (fun w => h' (l.down (inside l h) w))
      fun w => h' (l.down (inside l o) w.2)

theorem trim_edges {F : W.{u}} {f : Points G a →* Points G d} (c : Codes f F)
    (h : Own M (trimmed A D F)) : Edges (read H (trimmed A D F))
      (fun x : Points G a => pt H x) (fun x => pt H (f x)) := by
  intro z
  rw [trimmed_iff l a d c.1 h,product_range l a d z]
  constructor
  · rintro ⟨⟨⟨x,y⟩,e⟩,w⟩
    have k := (c.2 x y).mp ((at_pair l c.1 x y).mp ((PSet.Mem.congr_left e).mp w))
    exact ⟨x,by subst y; exact e⟩
  · rintro ⟨x,e⟩
    exact ⟨⟨(x,f x),e⟩,(PSet.Mem.congr_left e).mpr ((at_pair l c.1 x (f x)).mpr
      ((c.2 _ _).mpr rfl))⟩

theorem map_fun {f : Points G a →* Points G d} {F : W.{u}} (o : Own M F)
    (e : Edges (read H F) (fun x : Points G a => pt H x) (fun x => pt H (f x))) :
    MapsIn H A.carrier D.carrier F :=
  maps_in l a.car d.car o (e.function (reps l a) (unique l a) (fun _ => (reps l d).mem _))

end IU1796.OrdinaryGroups
