import RelativeZFC824
import IU222GraphRealApplication
import IU222SharedNatGraph

/-! Nominally instantiate the actual public L[p] construction in the
membership model used by §222. Normalizing its application does not
change any membership, object, or pure-language satisfaction. -/
open IU16410 IU823FO Classical
open IU222FO.GraphRealFacade IU222FO.SharedNatGraph

noncomputable section
namespace IU222FO.ActualRelative
universe u
variable {M : Model.{u}}

set_option maxHeartbeats 12000000
set_option maxRecDepth 5700

theorem zfRead (O : Model.{u}) : Brief824.ZF (withRead O) :=
  ⟨O.ext,O.empty_spec,O.pair_spec,O.union_spec,O.power_spec,O.infinity,O.foundation,
    O.separation,O.replacement,withRead_is_lawful O⟩

def toModel (X : Sets.{u}) (h : Brief824.ZF X) : Model.{u} :=
  ⟨X,h.ext,h.empty_spec,h.pair_spec,h.union_spec,h.power_spec,h.infinity,h.foundation,
    h.separation,h.replacement⟩

/-- This is graph representation of a real, not the older specialized
well-founded NOR Borel-code predicate. Every native real qualifies. -/
theorem parameter_real (p : Real M) :
    Brief824.real (withRead M) (characteristicGraph p) :=
  characteristicGraph_binary p

def inner (p : Real M) : Model.{u} :=
  toModel (Brief824.Relative.model (zfRead M) (characteristicGraph p))
    (Brief824.Relative.inner_zf (zfRead M) (characteristicGraph p))

def original (p : Real M) : Brief824.Inner (inner p).toSets (withRead M) :=
  Brief824.Relative.embedding (zfRead M) (characteristicGraph p)

def compare (p : Real M) : Embed (inner p) M :=
  let j := original p
  ⟨j.i,j.inj,j.mem,j.back,j.omega⟩

def innerGraph (p : Real M) : (inner p).obj :=
  Brief824.Relative.parameter (zfRead M) (parameter_real p)

theorem innerGraph_binary (p : Real M) : BinaryGraph (inner p) (innerGraph p) := by
  have law : LawfulApplication (inner p) := (original p).inside.application
  apply (original_map_iff_facade_map law (innerGraph p) (inner p).omega (inner p).two).mp
  exact Brief824.Relative.parameter_real (zfRead M) (parameter_real p)

def innerReal (p : Real M) : Real (inner p) := subsetReal (innerGraph p)

/-- Literal original outer parameter, not a newly chosen code. -/
theorem compare_graph (p : Real M) :
    (compare p).inc (innerGraph p) = characteristicGraph p := rfl

theorem compare_parameter (p : Real M) :
    (compare p).real (innerReal p) = p := by
  let e := compare p
  apply Real.by_bit
  intro i
  obtain ⟨j,rfl⟩ := e.nat_onto i
  change bit (e.real (innerReal p)) (e.nat j) = bit p (e.nat j)
  rw [← e.real_bit,show bit (innerReal p) j = val (inner p) (innerGraph p) j from
    subsetReal_read (innerGraph_binary p) j,e.nat_val]
  rw [show e.inc (innerGraph p) = characteristicGraph p from compare_graph p,
    (characteristicGraph_graph p).fun_eq]

/-- Reflect the exact checked ordinary inner construction on this
facade without asserting that the outer structure itself has Choice. -/
theorem actual_inner_zfc (p : Real M) :
    Brief824.Relative.pureZFC (inner p).toSets ∧
      (∀ x : M.obj, (∃ y : (inner p).obj, (compare p).inc y = x) ↔
        Brief824.Relative.inside (withRead M) (characteristicGraph p) x) ∧
      (∀ x : (inner p).obj, Brief824.Relative.inside (inner p).toSets (innerGraph p) x) ∧
      (∀ a : M.obj, (withRead M).Ordinal a →
        ∃ i : (inner p).obj, (inner p).toSets.Ordinal i ∧ (compare p).inc i = a) := by
  obtain ⟨zs,_,_,covers,range,_,_,ords,_,_,_,_⟩ :=
    Brief824.Relative.real_inner_zfc (zfRead M) (parameter_real p)
  exact ⟨zs,range,covers,ords⟩

end IU222FO.ActualRelative
