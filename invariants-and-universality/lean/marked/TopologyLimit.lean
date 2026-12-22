module

public import StableRun
public import LiteralCodes

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.HKLFusion

open HKLColoring HKLTerminal HKLSuccessor HKLOrdinal

instance (n : ℕ) : TopologicalSpace (Word n) := ⊥
instance (n : ℕ) : DiscreteTopology (Word n) := ⟨rfl⟩
instance (n : ℕ) : TopologicalSpace (Wire n) := ⊥
instance (n : ℕ) : DiscreteTopology (Wire n) := ⟨rfl⟩

/-- Actual initial word of a Cantor point. -/
def cut (x : Cantor) : (n : ℕ) → Word n
  | 0 => ()
  | n+1 => snoc (cut x n) (x n)

theorem wordList_cut (x : Cantor) (n : ℕ) :
    wordList n (cut x n) = List.ofFn (fun j : Fin n => x j.val) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ_last]; exact congrArg (· ++ [x n]) ih

theorem continuous_cut (n : ℕ) : Continuous (fun x : Cantor => cut x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (continuous_of_discreteTopology (f := fun w : Word n × Bool => snoc w.1 w.2)).comp
      (ih.prodMk (continuous_apply n))

/-- Insert a genuine finite word before a tail, with no permutation of
the tail's bit positions. -/
def prefixed {n : ℕ} (w : Word n) (x : Cantor) : Cantor :=
  fun j => if h : j < n then (wordList n w)[j]'(by rw [wordList_length]; exact h)
    else x (j - n)

@[simp] theorem cut_prefixed {n : ℕ} (w : Word n) (x : Cantor) :
    cut (prefixed w x) n = w := by
  apply wordList_injective n
  rw [wordList_cut]
  refine List.ext_getElem (by simp [wordList_length]) fun j hj _ => ?_
  have hj' : j < n := by simpa using hj
  rw [List.getElem_ofFn]
  exact dite_eq_left hj'

@[simp] theorem prefixed_tail {n : ℕ} (w : Word n) (x : Cantor) (j : ℕ) :
    prefixed w x (n+j) = x j := by
  have hj : ¬ n+j < n := by omega
  simp [prefixed, hj]

def branch {X : Type*} (D : Diagram X) (k : ℕ) (i : Bool) (x : Cantor) : Cantor :=
  prefixed (snoc (D.head k i) i) x

/-- The actual tail wire of birth k at stage k+1+m. -/
def tailWire (k : ℕ) (x : Cantor) : (m : ℕ) → Wire (k+1+m)
  | 0 => root k
  | m+1 => extendWire (tailWire k x m) (x m)

theorem continuous_tailWire (k m : ℕ) : Continuous (fun x : Cantor => tailWire k x m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    exact (continuous_of_discreteTopology
      (f := fun w : Wire (k+1+m) × Bool => extendWire w.1 w.2)).comp
      (ih.prodMk (continuous_apply m))

@[simp] theorem birth_tailWire (k : ℕ) (x : Cantor) (m : ℕ) :
    birth (k+1+m) (tailWire k x m) = k := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem ports_tailWire {X : Type*} (D : Diagram X) (k : ℕ) (x : Cantor) (m : ℕ) :
    ports D (k+1+m) (tailWire k x m) =
      (cut (branch D k false x) (k+1+m), cut (branch D k true x) (k+1+m)) := by
  induction m with
  | zero =>
    change (snoc (D.head k false) false,snoc (D.head k true) true) =
      (cut (prefixed (snoc (D.head k false) false) x) (k+1),
        cut (prefixed (snoc (D.head k true) true) x) (k+1))
    simp only [cut_prefixed]
  | succ m ih =>
    change (snoc (ports D (k+1+m) (tailWire k x m)).1 (x m),
      snoc (ports D (k+1+m) (tailWire k x m)).2 (x m)) =
      (snoc (cut (branch D k false x) (k+1+m)) (branch D k false x (k+1+m)),
        snoc (cut (branch D k true x) (k+1+m)) (branch D k true x (k+1+m)))
    rw [ih]
    simp only [branch,prefixed_tail]

/-- Coherent finite prefixes of length d+n. The coordinate is read at
stage j+1, not at an unverified limit of values. -/
def prefixLimit {d : ℕ} (s : (n : ℕ) → Prefix (d+n)) : Baire :=
  fun j => s (j+1) ⟨j,by omega⟩

theorem prefix_eq_of_le {d : ℕ} {s : (n : ℕ) → Prefix (d+n)}
    (hs : ∀ n (j : Fin (d+n)), s (n+1) j.castSucc = s n j)
    {a b j : ℕ} (hab : a ≤ b) (hj : j < d+a) :
    s b ⟨j,by omega⟩ = s a ⟨j,hj⟩ := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (hs b ⟨j,by omega⟩).trans ih

/-- Every coordinate of the local witnesses becomes literally constant along
any tail-cofinal sequence of levels. This uses product topology, not
compactness or closedness of the graph or of the live set. -/
theorem tendsto_prefixLimit {d : ℕ} {s : (n : ℕ) → Prefix (d+n)}
    (hs : ∀ n (j : Fin (d+n)), s (n+1) j.castSucc = s n j)
    (ι : ℕ → ℕ) (hi : Tendsto ι atTop atTop)
    {q : ℕ → Baire} (hq : ∀ n (j : Fin (d+ι n)), q n j.val = s (ι n) j) :
    Tendsto q atTop (𝓝 (prefixLimit s)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  apply (tendsto_congr' (f₁ := fun n => q n j) (f₂ := fun _ => prefixLimit s j) ?_).mpr
    tendsto_const_nhds
  filter_upwards [hi (eventually_ge_atTop (j+1))] with n hn
  change j+1 ≤ ι n at hn
  have hj : j < d + ι n := by omega
  exact (hq n ⟨j,hj⟩).trans (prefix_eq_of_le hs hn (by omega))

/-- The two simultaneous continuous lifts: one for vertices and one for
each birth's Baire decoder witness, with the hard equalities. -/
structure Fused {X : Type*} [TopologicalSpace X] (D : Diagram X) where
  vertex : Cantor → Baire
  wire : ℕ → Cantor → Baire
  vertexContinuous : Continuous vertex
  wireContinuous : ∀ k, Continuous (wire k)
  edge_eq : ∀ k x, D.edge k (wire k x) =
    (D.point (vertex (branch D k false x)),D.point (vertex (branch D k true x)))

/-- Final paragraph of the existence proof of Miller's local Theorem 5:
exact topology-limit fusion for both parities, on their actual wires.
The output asserts continuous homomorphisms, not embeddings. -/
theorem exists_fused {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    {D : Diagram X} {E : Setoid X} {G : Set (X × X)} {s : OState E G}
    (hD : Continuous D.point) (hEdge : ∀ k, Continuous (D.edge k)) (f : FusionInput D s) :
    Nonempty (Fused D) := by
  let pv (x : Cantor) (n : ℕ) (j : Fin (0+n)) :=
    (f.global n).vertex (cut x n) ⟨j.val,by simpa using j.isLt⟩
  -- A reducible cast-free form of the vertex record, to expose each bit.
  let vv (x : Cantor) : Baire := fun j => (f.global (j+1)).vertex (cut x (j+1)) ⟨j,by omega⟩
  let pw (k : ℕ) (x : Cantor) (m : ℕ) : Prefix (k+1+m) :=
    (f.global (k+1+m)).wire (tailWire k x m)
  let ww (k : ℕ) (x : Cantor) := prefixLimit (pw k x)
  have pvrewrite (x : Cantor) (n : ℕ) (j : Fin (0+n)) :
      pv x n j = (f.global n).vertex (cut x n) ⟨j.val,by simpa using j.isLt⟩ := by
    rfl
  have hpv (x : Cantor) (n : ℕ) (j : Fin (0+n)) :
      pv x (n+1) j.castSucc = pv x n j := by
    rw [pvrewrite,pvrewrite]
    exact (f.oneStep n).1 (cut x n) (x n) ⟨j.val,by simpa using j.isLt⟩
  have hpw (k : ℕ) (x : Cantor) (n : ℕ) (j : Fin (k+1+n)) :
      pw k x (n+1) j.castSucc = pw k x n j :=
    (f.oneStep (k+1+n)).2 (tailWire k x n) (x n) j
  have hvEq (x : Cantor) : prefixLimit (pv x) = vv x := by
    funext j
    exact pvrewrite x (j+1) ⟨j,by omega⟩
  refine ⟨⟨vv,ww,?_,?_,?_⟩⟩
  · exact continuous_pi fun j =>
      (continuous_of_discreteTopology (f := fun w : Word (j+1) =>
        (f.global (j+1)).vertex w ⟨j,by omega⟩)).comp (continuous_cut (j+1))
  · intro k
    exact continuous_pi fun j =>
      (continuous_of_discreteTopology (f := fun w : Wire (k+1+(j+1)) =>
        (f.global (k+1+(j+1))).wire w ⟨j,by omega⟩)).comp (continuous_tailWire k (j+1))
  · intro k x
    let qW (m : ℕ) := (f.localWitness (k+1+m)).wire (tailWire k x m)
    let qV (i : Bool) (m : ℕ) :=
      (f.localWitness (k+1+m)).vertex (cut (branch D k i x) (k+1+m))
    have hW : Tendsto qW atTop (𝓝 (ww k x)) :=
      tendsto_prefixLimit (hpw k x) id tendsto_id fun m j =>
        (f.admissible (k+1+m)).wirePrefix (tailWire k x m) j
    have ht : Tendsto (fun m : ℕ => k+1+m) atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [eventually_ge_atTop b] with m hm
      omega
    have hV (i : Bool) : Tendsto (qV i) atTop (𝓝 (vv (branch D k i x))) := by
      rw [← hvEq]
      refine tendsto_prefixLimit (hpv _) _ ht fun m j => ?_
      rw [pvrewrite]
      exact (f.admissible (k+1+m)).vertexPrefix (cut (branch D k i x) (k+1+m)) ⟨j.val,by simpa using j.isLt⟩
    have hh (m : ℕ) : D.edge k (qW m) = (D.point (qV false m),D.point (qV true m)) := by
      have h := (f.localWitness (k+1+m)).edge_eq (tailWire k x m)
      simpa only [birth_tailWire,ports_tailWire] using h
    exact tendsto_nhds_unique ((hEdge k).tendsto _ |>.comp hW)
      ((tendsto_congr' (Eventually.of_forall hh)).mpr
        ((hD.tendsto _ |>.comp (hV false)).prodMk_nhds (hD.tendsto _ |>.comp (hV true))))

end InvariantsUniversality.HKLFusion
end
