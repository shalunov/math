import IUGregoryActualRawBorelTestSetCalculus
import IUGregoryActualRawMembershipBorel
import IUGregoryActualCanonicalSharedTypedRawShape

open Set Function MeasureTheory
open scoped Classical

universe u v
namespace InvariantsUniversality.GregoryFragment
open RawBorelTest

section Shapes

variable {Z : Type u} [MeasurableSpace Z] (E : Z→ℕ→ℕ→Bool)
  (hE : ∀ a b,Measurable (fun z=>E z a b))
include hE

theorem raw_model_pair_borel (p a b : Z→ℕ) (hp : Measurable p) (ha : Measurable a) (hb : Measurable b) :
    RawBorelTest (fun z=>ModelsSetPair (rawMem (E z)) (p z) (a z) (b z)) := by
  let m (a b : Z→ℕ) (ha : Measurable a) (hb : Measurable b) :=
    measurableSet_rawMem_varying E a b hE ha hb
  exact existsTest (fun s : ℕ=>existsTest (fun t : ℕ=>
    conjunction (allTest (fun x=>iffTest (m (fun _=>x) (fun _=>s) measurable_const measurable_const)
      (numericEq (fun _=>x) a measurable_const ha)))
      (conjunction (allTest (fun x=>iffTest (m (fun _=>x) (fun _=>t) measurable_const measurable_const)
        (disjunction (numericEq (fun _=>x) a measurable_const ha)
          (numericEq (fun _=>x) b measurable_const hb))))
        (allTest (fun x=>iffTest (m (fun _=>x) p measurable_const hp) (constTest (x=s ∨ x=t)))))))

theorem raw_model_index_graph_borel {I : Type v} [Countable I]
    (idx val : Z→I→ℕ) (g : Z→ℕ)
    (hi : ∀ i,Measurable (fun z=>idx z i))
    (hv : ∀ i,Measurable (fun z=>val z i)) (hg : Measurable g) :
    RawBorelTest (fun z=>ModelsIndexGraph (rawMem (E z)) (idx z) (val z) (g z)) := by
  let mem (p : ℕ) := measurableSet_rawMem_varying E (fun _=>p) g hE measurable_const hg
  let pair (p : ℕ) (i : I) := raw_model_pair_borel E hE (fun _=>p) (fun z=>idx z i) (fun z=>val z i)
    measurable_const (hi i) (hv i)
  exact conjunction (allTest (fun i=>existsTest (fun p=>conjunction (mem p) (pair p i))))
    (allTest (fun p=>impliesTest (mem p) (existsTest (fun i=>pair p i))))

theorem raw_atom_frame_borel (x tag sym dom graph : Z→ℕ)
    (hx : Measurable x) (ht : Measurable tag) (hs : Measurable sym)
    (hd : Measurable dom) (hg : Measurable graph) :
    RawBorelTest (fun z=>RawAtomFrame (rawMem (E z)) (x z) (tag z) (sym z) (dom z) (graph z)) :=
  existsTest (fun p : ℕ=>existsTest (fun q : ℕ=>
    conjunction (raw_model_pair_borel E hE x tag (fun _=>p) hx ht measurable_const)
      (conjunction (raw_model_pair_borel E hE (fun _=>p) sym (fun _=>q) measurable_const hs measurable_const)
        (raw_model_pair_borel E hE (fun _=>q) dom graph measurable_const hd hg))))

theorem raw_typed_atom_borel (nums : Z→ℕ→ℕ)
    (hN : ∀ n,Measurable (fun z=>nums z n))
    (x tag sym : Z→ℕ) (hx : Measurable x) (ht : Measurable tag) (hl : Measurable sym)
    {k n : ℕ} (args : Fin k→Fin n) :
    RawBorelTest (fun z=>TypedRawAtomTape (E:=E z) (nums z) (x z) (tag z) (sym z) args) :=
  existsTest (fun g : ℕ=>
    conjunction (raw_atom_frame_borel E hE x tag sym (fun z=>nums z k) (fun _=>g)
      hx ht hl (hN k) measurable_const)
    (raw_model_index_graph_borel E hE (fun z (i : Fin k)=>nums z i) (fun z i=>nums z (args i))
      (fun _=>g) (fun i=>hN i) (fun i=>hN (args i)) measurable_const))

end Shapes
end InvariantsUniversality.GregoryFragment
