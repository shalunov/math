import IU311UnaryTests
import IU311RepeatedSymbols

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311MarkedBank IU311OrdinalReadout IU311Omit IU311BoardLaw
open IU311ActualSupport IU311UnaryBlocks IU311UnaryTests IU311RepeatedSymbols IU311ShapeExtension
open scoped Classical IU311FiniteSymbols Topology

namespace IU311RepeatedSupport

noncomputable def repPayload (r : Cantor) : Finset Cantor :=
  if h : ∃ F : Finset Cantor, ∃ k, symbol F k = r then Classical.choose h else ∅

theorem repPayload_symbol (F : Finset Cantor) (k : ℕ) : repPayload (symbol F k) = F := by
  let h : ∃ A : Finset Cantor, ∃ j, symbol A j = symbol F k := ⟨F,k,rfl⟩
  rw [repPayload,dite_eq_left h]
  obtain ⟨l,e⟩ := Classical.choose_spec h
  have eq : (Classical.choose h,l) = (F,k) := symbol_injective e
  exact (Prod.mk.inj eq).1

noncomputable def decodeSupport (F : Finset Cantor) : Finset Cantor := F.biUnion repPayload

variable {K : Type} {m : K → ℕ} {H : ∀ k, ListObservation (m k)}
  {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}

def repEmit (k : K) (s : Fin (m k) ↪ Xh) (w : Cantor) : Prop :=
  emitted (H := H) k (s.trans repeatEmbedding) w B

def repCore (m : K → ℕ) (H : ∀ k, ListObservation (m k))
    (B : ActualThreeColumnBank U) (w : Cantor) : Set Cantor :=
  {r | ∀ (k : K) (s : Fin (m k) ↪ Xh), repEmit (H := H) (B := B) k s w → r ∈ tupleUnion s}

theorem rep_symbol_of_member {n : ℕ} {s : Fin n ↪ Xh} {x : Cantor}
    (h : x ∈ tupleUnion (s.trans repeatEmbedding)) :
    ∃ F : Finset Cantor, ∃ k, symbol F k = x ∧ (repPayload x : Set Cantor) ⊆ tupleUnion s := by
  obtain ⟨i,A,ha,k,eq⟩ := mem_iUnion.mp h
  refine ⟨A,k,eq,?_⟩
  rw [← eq,repPayload_symbol]
  intro r hr
  exact mem_iUnion.mpr ⟨i,ha hr⟩

theorem decoded_subset {n : ℕ} {s : Fin n ↪ Xh} {F : Finset Cantor}
    (h : (F : Set Cantor) ⊆ tupleUnion (s.trans repeatEmbedding)) :
    (decodeSupport F : Set Cantor) ⊆ tupleUnion s := by
  intro r hr
  obtain ⟨a,ha,hr'⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨_,_,_,le⟩ := rep_symbol_of_member (h ha)
  exact le hr'

theorem decoded_local_columns {n : ℕ} {s t : Fin n ↪ Xh} {F : Finset Cantor}
    (h : (F : Set Cantor) ⊆ tupleUnion (s.trans repeatEmbedding))
    (same : ∀ r ∈ decodeSupport F, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val) :
    ∀ r ∈ F, ∀ i, r ∈ ((s.trans repeatEmbedding) i).val ↔ r ∈ ((t.trans repeatEmbedding) i).val := by
  intro r hr i
  obtain ⟨A,k,e,_⟩ := rep_symbol_of_member (h hr)
  have sub : A ⊆ decodeSupport F := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨r,hr,by rw [← e,repPayload_symbol]; exact hz⟩
  change r ∈ supportSymbols (s i).val ↔ r ∈ supportSymbols (t i).val
  rw [← e,symbol_mem,symbol_mem]
  exact ⟨fun h z hz => (same z (sub hz) i).mp (h hz),
    fun h z hz => (same z (sub hz) i).mpr (h hz)⟩

/-- The final repeated-symbol precomposition retains the actual finite
global intersection and column locality: the new support is the union
of the finite payloads of the old least representative labels. -/
theorem repeated_exact_support (bank : GoodBank m H B) (pos : ∀ k, 0 < m k) {w : Cantor}
    (occ : ∃ (k : K) (s : Fin (m k) ↪ Xh), repEmit (H := H) (B := B) k s w) :
    ∃ D : Finset Cantor, (D : Set Cantor) = repCore m H B w ∧
      ∀ (k : K) (s t : Fin (m k) ↪ Xh), shape s = shape t →
        (∀ r ∈ D, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val) →
        (repEmit (H := H) (B := B) k s w ↔ repEmit (H := H) (B := B) k t w) := by
  obtain ⟨k,s,hs⟩ := occ
  obtain ⟨F,Fcore,oldLoc⟩ := actual_finite_intersection_support bank pos
    ⟨k,s.trans repeatEmbedding,hs⟩
  let D := decodeSupport F
  have raw (k : K) (s : Fin (m k) ↪ Xh) (h : repEmit (H := H) (B := B) k s w) :
      (F : Set Cantor) ⊆ tupleUnion (s.trans repeatEmbedding) := by
    intro r hr
    have hm : r ∈ intersectionSupport m H B w := Fcore ▸ hr
    exact hm k (s.trans repeatEmbedding) h
  have forward (k : K) (s t : Fin (m k) ↪ Xh) (eq : shape s = shape t)
      (hr : ∀ r ∈ D, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val)
      (h : repEmit (H := H) (B := B) k s w) : repEmit (H := H) (B := B) k t w := by
    have shapes : shape (s.trans repeatEmbedding) = shape (t.trans repeatEmbedding) :=
      (shape_preserved s).trans (eq.trans (shape_preserved t).symm)
    exact (oldLoc k _ _ shapes (decoded_local_columns (raw k s h) hr)).mp h
  refine ⟨D,?_,?_⟩
  · ext r
    constructor
    · intro h k t ht
      exact decoded_subset (raw k t ht) h
    · intro h
      obtain ⟨t,u,st,su,hc,eq⟩ := two_injective_completions (pos k) s D
        (fun x hx => mem_iUnion.mp (decoded_subset (raw k s hs) hx))
      have ht := forward k s t st.symm (fun r hr i => ((hc r hr i).1).symm) hs
      have hu := forward k s u su.symm (fun r hr i => ((hc r hr i).2).symm) hs
      have rt : r ∈ tupleUnion t ∩ tupleUnion u := ⟨h k t ht,h k u hu⟩
      exact eq ▸ rt
  · intro k s t eq h
    exact ⟨forward k s t eq h,forward k t s eq.symm (fun r hr i => (h r hr i).symm)⟩

def repUnary (k : K) (one : m k = 1) (s : Xh) (w : Cantor) : Prop :=
  repEmit (H := H) (B := B) k (unaryTuple one s) w

theorem repUnary_agrees (k : K) (one : m k = 1) (s : Xh) (w : Cantor) :
    repUnary (H := H) (B := B) k one s w ↔
      uEmit (H := H) (B := B) k one (repeatEmbedding s) w := Iff.rfl

theorem repeated_unary_support (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (k : K) (one : m k = 1) {w : Cantor}
    (occ : ∃ s : Xh, repUnary (H := H) (B := B) k one s w) (t : Xh) :
    repUnary (H := H) (B := B) k one t w ↔ repCore m H B w ⊆ t.val := by
  obtain ⟨s,hs⟩ := occ
  obtain ⟨D,eq,hloc⟩ := repeated_exact_support bank pos ⟨k,unaryTuple one s,hs⟩
  constructor
  · intro ht r hr
    simpa only [unary_tupleUnion] using hr k (unaryTuple one t) ht
  · intro h
    apply (hloc k (unaryTuple one s) (unaryTuple one t) (unary_same_shape one s t) ?_).mp hs
    intro r hr i
    have e : r ∈ repCore m H B w := by rw [← eq]; exact hr
    have hS : r ∈ s.val := by simpa only [unary_tupleUnion] using e k (unaryTuple one s) hs
    exact ⟨fun _ => h e,fun _ => hS⟩

def repeatBlock (k : K) (one : m k = 1) (F : Finset Cantor) : Set Cantor :=
  {w | (∃ s : Xh, repUnary (H := H) (B := B) k one s w) ∧
    (F : Set Cantor) = repCore m H B w}

end IU311RepeatedSupport

#print axioms IU311RepeatedSupport.repeated_exact_support
#print axioms IU311RepeatedSupport.repeated_unary_support
