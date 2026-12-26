import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Fin.Tuple.Basic

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

abbrev Witness := ℕ → ℕ
abbrev Word := Σ n : ℕ, Fin n → ℕ

def Extends (w : Witness) (p : Word) : Prop := ∀ i : Fin p.1, w i.val = p.2 i

def initialWord (w : Witness) (n : ℕ) : Word := ⟨n,fun i => w i.val⟩

def child (p : Word) (i : ℕ) : Word := ⟨p.1+1, Fin.snoc p.2 i⟩

theorem extends_child {w : Witness} {p : Word} (h : Extends w p) :
    Extends w (child p (w p.1)) := by
  change ∀ i : Fin (p.1+1), w i.val = Fin.snoc (α := fun _ => ℕ) p.2 (w p.1) i
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.val_last,Fin.snoc_last]
  · simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using h j

variable {Z : Type*}

def projectionAt (W : Set (Z × Witness)) (p : Word) : Set Z :=
  {z | ∃ w, Extends w p ∧ (z,w)∈W}

def emptyWord := initialWord (fun _ => 0) 0

variable [TopologicalSpace Z]

def B0 (W : Set (Z × Witness)) (p : Word) := closure (projectionAt W p)

theorem analytic_closed_projection [T2Space Z] {R : Set Z} (hR : AnalyticSet R) :
    ∃ W : Set (Z × Witness), IsClosed W ∧ projectionAt W emptyWord = R := by
  rw [AnalyticSet] at hR
  rcases hR with h0 | ⟨f,hf,hRange⟩
  · refine ⟨∅,isClosed_empty,?_⟩
    rw [h0]
    ext z
    simp [projectionAt]
  · refine ⟨{q | q.1 = f q.2},isClosed_eq continuous_fst (hf.comp continuous_snd),?_⟩
    rw [← hRange]
    ext z
    constructor
    · rintro ⟨w,_,h⟩
      exact ⟨w,(show z = f w from h).symm⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w,fun i => Fin.elim0 i,rfl⟩

theorem witness_of_all_closures {W : Set (Z × Witness)} (hW : IsClosed W)
    {z : Z} {w : Witness} (hz : ∀ k, z ∈ B0 W (initialWord w k)) : (z,w) ∈ W := by
  apply hW.closure_subset
  apply mem_closure_iff.2
  intro U hU hp
  obtain ⟨A,hA,V,hV,hsub⟩ := mem_nhds_prod_iff.1 (hU.mem_nhds hp)
  obtain ⟨_,⟨x,k,rfl⟩,hw,hV'⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.1 hV
  obtain ⟨a,ha,v,hv,hav⟩ := mem_closure_iff_nhds.1 (hz k) A hA
  have hvc : v ∈ PiNat.cylinder w k := fun i hi => hv ⟨i,hi⟩
  rw [PiNat.mem_cylinder_iff_eq.1 hw] at hvc
  exact ⟨(a,v),hsub ⟨ha,hV' hvc⟩,hav⟩

theorem witness_of_branch_limits {W : Set (Z × Witness)} (hW : IsClosed W)
    {a : ℕ → Z} {z : Z} {w : Witness} (ha : Tendsto a atTop (𝓝 z))
    (h : ∀ k, ∀ᶠ n in atTop, a n ∈ B0 W (initialWord w k)) : (z,w) ∈ W :=
  witness_of_all_closures hW fun k => isClosed_closure.mem_of_tendsto ha (h k)

#print axioms analytic_closed_projection
#print axioms witness_of_all_closures
#print axioms witness_of_branch_limits

end InvariantsUniversality.LeastSupports.IdealField
