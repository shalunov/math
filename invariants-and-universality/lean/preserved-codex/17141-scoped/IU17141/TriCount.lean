import IU17141.Triangulation
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact dart count for the alternating-ear enlargement. -/
namespace PlanarHost
universe u

theorem zig_order {m : ℕ} {i j : Fin m} (h : i.val < j.val) :
    zig i j ↔ i.val+1 = j.val ∨ i.val+j.val = m ∨ i.val+j.val+1 = m := by
  simp only [zig, Ne, faceSucc, Fin.ext_iff]
  split_ifs <;> simp only <;> omega

private abbrev ZigDart (m : ℕ) := {p : Fin m × Fin m // zig p.1 p.2}
private abbrev Forward (m : ℕ) := {p : Fin m × Fin m // zig p.1 p.2 ∧ p.1.val < p.2.val}

/-- The linear chain has m-1 edges. The other edges have each possible gap
from 2 through m-1 exactly once, including the wrap-around edge at gap m-1. -/
private def byGap {m : ℕ} : Fin (m-1) ⊕ Fin (m-2) → Forward m
  | .inl i =>
    ⟨(⟨i.val,by omega⟩, ⟨i.val+1,by omega⟩), (zig_order (by dsimp; omega)).mpr
      (Or.inl rfl), by dsimp; omega⟩
  | .inr i =>
    let a := (m - (i.val+2))/2
    ⟨(⟨a, by unfold a; omega⟩, ⟨a+i.val+2, by unfold a; omega⟩),
      (zig_order (by dsimp; omega)).mpr (by dsimp [a]; omega), by dsimp; omega⟩

private theorem byGap_bijective (m : ℕ) : Function.Bijective (byGap (m:=m)) := by
  constructor
  · rintro (i|i) (j|j) h
    all_goals simp only [byGap, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    all_goals first | (congr 1; ext; omega) | omega
  · rintro ⟨⟨i,j⟩,hz,hi⟩
    change i.val < j.val at hi
    have hh := (zig_order hi).mp hz
    by_cases he : i.val+1 = j.val
    · refine ⟨.inl ⟨i.val,by omega⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> ext <;> dsimp [byGap]; omega
    · refine ⟨.inr ⟨j.val-i.val-2,by omega⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> ext <;> dsimp [byGap] <;> omega

private def bothWays {m : ℕ} : Forward m ⊕ Forward m → ZigDart m
  | .inl p => ⟨p.1,p.2.1⟩
  | .inr p => ⟨p.1.swap,zig_symm p.2.1⟩

private theorem bothWays_bijective (m : ℕ) : Function.Bijective (bothWays (m:=m)) := by
  constructor
  · rintro (⟨⟨i,j⟩,_,hi⟩|⟨⟨i,j⟩,_,hi⟩) (⟨⟨u,v⟩,_,hu⟩|⟨⟨u,v⟩,_,hu⟩) h
    all_goals
      simp only [bothWays, Prod.swap, Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      first | rfl | (dsimp at hi hu; omega)
  · rintro ⟨⟨i,j⟩,h⟩
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => h.1 (Fin.ext e)) with hi|hi
    · exact ⟨.inl ⟨(i,j),h,hi⟩,rfl⟩
    · exact ⟨.inr ⟨(j,i),zig_symm h,hi⟩,rfl⟩

theorem zig_count (m : ℕ) (hm : 3 ≤ m) :
    Nat.card {p : Fin m × Fin m // zig p.1 p.2} + 6 = 4*m := by
  change Nat.card (ZigDart m) + 6 = 4*m
  rw [← Nat.card_congr (Equiv.ofBijective _ (bothWays_bijective m)), Nat.card_sum,
    ← Nat.card_congr (Equiv.ofBijective _ (byGap_bijective m)), Nat.card_sum, Nat.card_fin,
    Nat.card_fin]
  omega

variable {V : Type u} {G : SimpleGraph V}

private def endpoint (d : G.Dart) : Bool → V
  | false => d.fst
  | true => d.snd

private theorem endpoint_injective (d : G.Dart) : Function.Injective (endpoint d) := by
  rintro (_|_) (_|_) h
  · rfl
  · exact False.elim (d.fst_ne_snd h)
  · exact False.elim (d.snd_ne_fst h)
  · rfl

private theorem endpoint_spec (d : G.Dart) (b : Bool) :
    endpoint d b = d.fst ∨ endpoint d b = d.snd := by cases b <;> simp [endpoint]

/-- Old darts, old-to-new and new-to-old darts, and the triangulated polygons. -/
private abbrev Pieces (F : FaceSystem G) :=
  G.Dart ⊕ G.Dart × Bool ⊕ G.Dart × Bool ⊕ (Σ f, ZigDart (F.len f))

private def assemble (F : FaceSystem G) : Pieces F → (triangulate F).Dart
  | .inl d => ⟨(.inl d.fst,.inl d.snd),d.adj⟩
  | .inr (.inl (d,b)) => ⟨(.inl (endpoint d b),.inr d),endpoint_spec d b⟩
  | .inr (.inr (.inl (d,b))) => ⟨(.inr d,.inl (endpoint d b)),endpoint_spec d b⟩
  | .inr (.inr (.inr ⟨f,p⟩)) =>
    ⟨(.inr (F.order ⟨f,p.1.1⟩),.inr (F.order ⟨f,p.1.2⟩)),⟨f,_,_,rfl,rfl,p.2⟩⟩

private theorem assemble_bijective (F : FaceSystem G) : Function.Bijective (assemble F) := by
  constructor
  · rintro (d|⟨d,b⟩|⟨d,b⟩|⟨f,p⟩) (e|⟨e,c⟩|⟨e,c⟩|⟨g,q⟩) h
    all_goals simp [SimpleGraph.Dart.ext_iff, assemble] at h
    · exact congrArg Sum.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))
    · obtain ⟨he,hde⟩ := h
      obtain rfl := SimpleGraph.Dart.ext d e hde
      rw [endpoint_injective _ he]
    · obtain ⟨hde,he⟩ := h
      obtain rfl := SimpleGraph.Dart.ext d e hde
      rw [endpoint_injective _ he]
    · obtain ⟨⟨rfl,he⟩,_,he'⟩ := h
      have hp : p = q := Subtype.ext (Prod.ext (eq_of_heq he) (eq_of_heq he'))
      rw [hp]
  · rintro ⟨⟨(x|d),(y|e)⟩,h⟩
    · exact ⟨.inl ⟨(x,y),h⟩,rfl⟩
    · change x = e.fst ∨ x = e.snd at h
      rcases h with rfl|rfl
      · exact ⟨.inr (.inl (e,false)),rfl⟩
      · exact ⟨.inr (.inl (e,true)),rfl⟩
    · change y = d.fst ∨ y = d.snd at h
      rcases h with rfl|rfl
      · exact ⟨.inr (.inr (.inl (d,false))),rfl⟩
      · exact ⟨.inr (.inr (.inl (d,true))),rfl⟩
    · obtain ⟨f,i,j,rfl,rfl,hz⟩ := h
      exact ⟨.inr (.inr (.inr ⟨f,⟨(i,j),hz⟩⟩)),rfl⟩

private theorem polygons_card (F : FaceSystem G) :
    Nat.card (Σ f, ZigDart (F.len f)) + F.count * 6 = 4 * Nat.card G.Dart := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun f _ => zig_count (F.len f) (F.ge f))
  rw [← Nat.card_congr F.order, Nat.card_sigma, Nat.card_sigma]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at h
  simpa only [Nat.card_fin] using h

/-- The Euler equation for a sphere triangulation follows from that for the
original face system by counting every edge of the enlargement. -/
theorem triCount [Finite V] (F : FaceSystem G)
    (h : Nat.card V + F.count = Nat.card G.edgeSet + 2) :
    Nat.card (triangulate F).edgeSet + 6 = 3 * Nat.card (V ⊕ G.Dart) := by
  have : Finite G.Dart := Finite.of_equiv _ F.order
  have hp := Nat.card_congr (Equiv.ofBijective _ (assemble_bijective F))
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  unfold Pieces at hp
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, hb, dart_card (triangulate F)] at hp
  rw [Nat.card_sum]
  have hg := dart_card G
  have hc := polygons_card F
  omega

end PlanarHost
