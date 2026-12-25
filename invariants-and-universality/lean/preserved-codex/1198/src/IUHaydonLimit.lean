import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousMap.Basic

/-! Haydon systems, C1–C2. At a limit stage take the closed set of
coherent threads with the subspace topology of the full product. -/

namespace Haydon

variable {ι : Type} [LinearOrder ι] {K : ι → Type} [∀ i, TopologicalSpace (K i)]
    (p : ∀ i j : ι, i ≤ j → C(K j, K i))

abbrev Limit := {x : ∀ i, K i // ∀ i j h, p i j h (x j) = x i}

def proj (i : ι) : C(Limit p, K i) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

variable [∀ i, T2Space (K i)]

theorem isClosed_limit :
    IsClosed {x : ∀ i, K i | ∀ i j h, p i j h (x j) = x i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq ((p i j h).continuous.comp (continuous_apply j)) (continuous_apply i)

theorem t2Space_limit : T2Space (Limit p) := inferInstance

variable [∀ i, CompactSpace (K i)]

instance compactSpace : CompactSpace (Limit p) :=
  isCompact_iff_compactSpace.mp (isClosed_limit p).isCompact

variable [Nonempty ι] [∀ i, Nonempty (K i)]
    (hid : ∀ i x, p i i le_rfl x = x)
    (hcomp : ∀ i j k (h : i ≤ j) (g : j ≤ k) x, p i j h (p j k g x) = p i k (h.trans g) x)
    (hs : ∀ i j h, Function.Surjective (p i j h))

include hid hcomp hs in
/-- Fix a coordinate value. Coherence up through any one stage can be
attained by lifting to the later of that stage and the fixed coordinate.
These closed sets decrease with the stage, so compactness gives a thread. -/
theorem proj_surjective (i : ι) : Function.Surjective (proj p i) := by
  classical
  intro y
  let S (t : ι) := {x : ∀ a, K a | x i = y ∧
    ∀ a b (h : a ≤ b), b ≤ t → p a b h (x b) = x a}
  have closed (t : ι) : IsClosed (S t) := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (continuous_apply i) continuous_const).inter
      (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun h =>
        isClosed_iInter fun _ => isClosed_eq
          ((p a b h).continuous.comp (continuous_apply b)) (continuous_apply a))
  have directed : Directed (· ⊇ ·) S := by
    have mono {s t : ι} (hst : s ≤ t) : S t ⊆ S s :=
      fun _ hx => ⟨hx.1, fun a b h hb => hx.2 a b h (hb.trans hst)⟩
    exact fun s t => ⟨max s t, mono (le_max_left _ _), mono (le_max_right _ _)⟩
  have inhabited (t : ι) : (S t).Nonempty := by
    obtain ⟨k,hik,htk,z,hz⟩ :
        ∃ k, ∃ hik : i ≤ k, t ≤ k ∧ ∃ z : K k, p i k hik z = y := by
      rcases le_total t i with h | h
      · exact ⟨i, le_rfl, h, y, hid i y⟩
      · exact ⟨t, h, le_rfl, hs i t h y⟩
    let x (a : ι) : K a :=
      if h : a ≤ k then p a k h z else Classical.choice (inferInstance : Nonempty (K a))
    have hx (a : ι) (ha : a ≤ k) : x a = p a k ha z := dite_eq_left ha
    refine ⟨x, (hx i hik).trans hz, ?_⟩
    intro a b h hb
    have hbk := hb.trans htk
    rw [hx b hbk, hx a (h.trans hbk)]
    exact hcomp a b k h hbk z
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    directed inhabited (fun t => (closed t).isCompact) closed
  have hx' := Set.mem_iInter.mp hx
  exact ⟨⟨x, fun a b h => (hx' b).2 a b h le_rfl⟩, (hx' i).1⟩

include hid hcomp hs in
theorem limit_nonempty : Nonempty (Limit p) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨y⟩ := (inferInstance : Nonempty (K i))
  obtain ⟨x,_⟩ := proj_surjective p hid hcomp hs i y
  exact ⟨x⟩

#print axioms isClosed_limit
#print axioms t2Space_limit
#print axioms compactSpace
#print axioms proj
#print axioms proj_surjective
#print axioms limit_nonempty
end Haydon
