import CubeReflection1796
import CollapsedFunctions1794

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}

open IU1794.Extension.Internal
universe v w
variable {I : Type v} {J : Type w} {X Y R : SetObj.{u}} {x y : I → SetObj.{u}}

/-- All members, including all extensional representatives. -/
def Spans (X : SetObj.{u}) (x : I → SetObj.{u}) :=
  ∀ z : SetObj.{u}, z ∈ X ↔ ∃ i, z.Equiv (x i)

def Distinct (x : I → SetObj.{u}) := ∀ ⦃i j⦄, (x i).Equiv (x j) → i = j

def Edges (R : SetObj.{u}) (x y : I → SetObj.{u}) :=
  Spans R (fun i => pairSet (x i) (y i))

theorem Spans.mem (h : Spans X x) (i : I) : x i ∈ X := (h _).mpr ⟨i,.refl _⟩

theorem Edges.read (e : Edges R x y) (d : Distinct x) (i : I) (z : SetObj.{u}) :
    pairSet (x i) z ∈ R ↔ z.Equiv (y i) := by
  constructor
  · intro h
    obtain ⟨j,t⟩ := (e _).mp h
    obtain ⟨r,s⟩ := groundPair_inj t
    exact (d r).symm ▸ s
  · intro h
    exact (e _).mpr ⟨i,pairSet_congr (.refl _) h⟩

theorem Edges.function (e : Edges R x y) (a : Spans X x) (d : Distinct x)
    (b : ∀ i, y i ∈ Y) : SetFunction X Y R := by
  constructor
  · intro z hz
    obtain ⟨i,h⟩ := (e z).mp hz
    exact ⟨_,a.mem i,_,b i,h⟩
  intro z hz
  obtain ⟨i,h⟩ := (a z).mp hz
  have w (t) : pairSet z t ∈ R ↔ PSet.Equiv t (y i) :=
    (PSet.Mem.congr_left (pairSet_congr h (.refl _))).trans (e.read d i t)
  exact ⟨⟨_,b i,(w _).mpr (.refl _)⟩,
    fun s _ t _ hs ht => ((w _).mp hs).trans ((w _).mp ht).symm⟩

def both (x : I → SetObj.{u}) (v : J → SetObj.{u}) (i : I × J) :=
  pairSet (x i.1) (v i.2)

theorem Distinct.both {v : J → SetObj.{u}} (d : Distinct x) (h : Distinct v) :
    Distinct (OrdinaryGroups.both x v) := by
  intro i j e
  obtain ⟨a,b⟩ := groundPair_inj e
  exact Prod.ext (d a) (h b)

end IU1796.OrdinaryGroups
