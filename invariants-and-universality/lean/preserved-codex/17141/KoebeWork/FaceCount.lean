import KoebeWork.Base
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Count oriented face orbits using darts of the sphere. -/

namespace PlanarHost.PackingData

open SimpleGraph Finset
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V}
variable (P : PackingData G a b c)

/-- The three directed sides of the face incident to a dart on its left. -/
def faceSet (d : G.Dart) : Set G.Dart :=
  {e | e = d ∨ e = P.rot d ∨ e = P.rot (P.rot d)}

/-- Each oriented face is represented by its set of three darts. -/
abbrev Face := Set.range P.faceSet

def face (d : G.Dart) : P.Face := ⟨P.faceSet d, d, rfl⟩

theorem face_surjective : Function.Surjective P.face := by
  rintro ⟨_, d, rfl⟩
  exact ⟨d, rfl⟩

@[simp] theorem face_rot (d : G.Dart) : P.face (P.rot d) = P.face d := by
  apply Subtype.ext
  change P.faceSet (P.rot d) = P.faceSet d
  ext e
  simp only [faceSet, Set.mem_ofPred_eq, rot_three]
  exact ⟨fun h => h.elim (fun u => .inr (.inl u)) (fun v => v.elim
    (fun u => .inr (.inr u)) Or.inl), fun h => h.elim (fun u => .inr (.inr u))
    (fun v => v.elim Or.inl (fun u => .inr (.inl u)))⟩

theorem face_eq_iff (e d : G.Dart) :
    P.face e = P.face d ↔ e = d ∨ e = P.rot d ∨ e = P.rot (P.rot d) := by
  constructor
  · intro h
    have he : e ∈ (P.face e).val := Or.inl rfl
    rw [h] at he
    exact he
  · rintro (rfl | rfl | rfl) <;> simp

instance face_finite [Finite V] : Finite P.Face := by
  let := Fintype.ofFinite V
  exact Finite.of_surjective P.face P.face_surjective

theorem rot_ne (d : G.Dart) : P.rot d ≠ d := by
  intro h
  exact d.snd_ne_fst (congrArg (fun e : G.Dart => e.fst) h)

theorem rot_two_ne (d : G.Dart) : P.rot (P.rot d) ≠ d := by
  intro h
  exact d.fst_ne_snd ((P.rot_two_snd d).symm.trans (congrArg (fun e : G.Dart => e.snd) h))

theorem face_fibers [Fintype G.Dart] (x : P.Face) :
    (univ.filter fun d => P.face d = x).card = 3 := by
    obtain ⟨d, rfl⟩ := P.face_surjective x
    have h : (univ.filter fun e => P.face e = P.face d) =
        {d, P.rot d, P.rot (P.rot d)} := by
      ext e
      simp [P.face_eq_iff]
    rw [h, card_insert_of_notMem, card_pair (P.rot_ne (P.rot d)).symm]
    simp [Ne.symm (P.rot_ne d), Ne.symm (P.rot_two_ne d)]

theorem face_card [Finite V] : Nat.card P.Face * 3 = 2 * Nat.card G.edgeSet := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite P.Face
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := P.face)
    (fun _ _ => mem_univ _)
  simp only [P.face_fibers, sum_const, card_univ, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card, ← h, G.dart_card_eq_twice_card_edges,
    Nat.card_eq_fintype_card, card_edgeSet]

theorem eulerFaces [Finite V] :
    Nat.card V + Nat.card P.Face = Nat.card G.edgeSet + 2 := by
  have := P.face_card
  have := P.euler
  omega

/-- All vertices of the face belong to the given vertex set. -/
def Full (s : Finset V) (f : P.Face) : Prop :=
  ∀ d : G.Dart, P.face d = f → d.fst ∈ s

theorem full_iff (s : Finset V) (d : G.Dart) :
    P.Full s (P.face d) ↔ d.fst ∈ s ∧ d.snd ∈ s ∧ (P.rot d).snd ∈ s := by
  constructor
  · intro h
    exact ⟨h d rfl, h (P.rot d) (P.face_rot d), h (P.rot (P.rot d)) (by simp)⟩
  · rintro ⟨h₁,h₂,h₃⟩ e he
    rcases (P.face_eq_iff _ _).mp he with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃

end
end PlanarHost.PackingData
