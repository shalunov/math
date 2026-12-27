import GraphRange1796
import SetPresentation1794

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

abbrev read (H : FilterOn M Cube.Condition.{u}) (x : W.{u}) := eval Cube.cube H x
abbrev Linked (H : FilterOn M Cube.Condition.{u}) (m : Interpretation G K fixedTheta) :=
  Ordinary.Link Cube.cube H m

theorem faithful (H : FilterOn M Cube.Condition.{u}) : Faithful Cube.cube H :=
  fun p hp ⟨q,hq,e⟩ => H.upward q hq p hp (reflects e)

def SameGround (H : FilterOn M Cube.Condition.{u}) (G : Generic M C.{u})
    (b : Model G K fixedTheta) :=
  ∃ m : Interpretation G K fixedTheta, m.model = b ∧ Linked H m ∧
    Evaluation Cube.cube H K fixedTheta ∧ orderSet M Cube.Condition ∈ base M ∧
    ∃ g ∈ extension H, GenericSet M Cube.Condition g ∧ Ordinary.Tracks H g ∧
      (byNames (base M) (axisSet M Cube.Condition) g).Equiv (extension H) ∧
      ∀ x : W.{u}, Own M x →
        old M (encode Cube.cube x) ∈ base M ∧
        IsName (axisSet M Cube.Condition) (old M (encode Cube.cube x)) ∧
        (evalAt (axisSet M Cube.Condition) g (old M (encode Cube.cube x))).Equiv (read H x)

theorem same_ground :
    ∀ᶠ M in club, ∀ H : FilterOn M Cube.Condition.{u}, ∀ G : Generic M C.{u},
      ∀ b : Model G K fixedTheta, Projects Cube.cube H G → SameGround H G b := by
  filter_upwards [interpretation (B := C.{u}) K fixedTheta,evaluate_all Cube.cube K fixedTheta,
    present_filter Cube.cube K fixedTheta] with M i e p H G b h
  let m := i G b
  obtain ⟨l,v⟩ := e H G m h (faithful H)
  obtain ⟨o,g,hg,s,t⟩ := p H v
  refine ⟨m,rfl,l,v,o,g,hg,s,t,byNames_eq t,fun x hx => ?_⟩
  obtain ⟨z,r,c⟩ := v.pairName _ hx
  exact ⟨z,(isName _).mpr r,(Ordinary.agree t _).trans c⟩

variable (l : Linked H m) {x y : W.{u}}
include l

theorem inside (hx : Own M x) : read H x ∈ extension H :=
  l.toChart.eval_in l.code hx

theorem member (hx : Own M x) (hy : Own M y) : read H x ∈ read H y ↔ In G x y :=
  (l.toChart.mem hx hy).trans (l.proj _).symm

theorem equal (hx : Own M x) (hy : Own M y) : (read H x).Equiv (read H y) ↔ Same G x y :=
  (l.toChart.eq hx hy).trans (l.proj _).symm

theorem as_name (hy : Own M y) {z : SetObj.{u}} (hz : z ∈ read H y) :
    ∃ x, Own M x ∧ In G x y ∧ z.Equiv (read H x) := by
  obtain ⟨x,hx,e⟩ := (l.toChart.range l.code l.read l.faithful z).mp (l.down (inside l hy) hz)
  exact ⟨x,hx,(member l hx hy).mp ((PSet.Mem.congr_left e).mp hz),e⟩

end IU1796.OrdinaryGroups
