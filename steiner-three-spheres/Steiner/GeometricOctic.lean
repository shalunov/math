module
public import Steiner.Disphenoid

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner


namespace Disphenoid
open Elim

lemma flip {x y h : ℝ} (e : E 2125 2125 h 288 x y = 0) :
    E 2125 2125 h 288 y x = 0 := by
  unfold E at *
  linear_combination e

lemma options : ∀ i j k : I, i < j → j < k →
    (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=1 ∧ k=3) ∨
    (i=0 ∧ j=2 ∧ k=3) ∨ (i=1 ∧ j=2 ∧ k=3) := by decide

lemma root_at {i j k : I} {x y z : ℝ} (s : Sorted (i,j,k))
    (ht : T.distinct i j k (x,y,z)) :
    octic x = 0 ∨ octic y = 0 ∨ octic z = 0 := by
  obtain ⟨_,_,_,a,b,c⟩ := ht
  rcases options i j k s.1 s.2 with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inl (octic_root (contactEquation dot01 a) (contactEquation dot02 b)
      (contactEquation dot12 c))
  · exact Or.inr (Or.inl (octic_root (flip (contactEquation dot01 a))
      (contactEquation dot13 c) (contactEquation dot03 b)))
  · exact Or.inr (Or.inl (octic_root (contactEquation dot23 c)
      (flip (contactEquation dot02 a)) (flip (contactEquation dot03 b))))
  exact Or.inr (Or.inr (octic_root (flip (contactEquation dot23 c))
      (flip (contactEquation dot13 b)) (flip (contactEquation dot12 a))))

theorem root_of_strict (S : T.Strict) :
    ∃ b ∈ S.val, octic (1-b.radius) = 0 := by
  obtain ⟨p,rfl⟩ := T.assign_surjective S
  have hs : Sorted p.val :=
    (p.property.resolve_right (fun h => (separation h.1.2).not_ge h.2.le)).1
  suffices hh : ∀ u : XYZ, T.valid p.val u →
      ∃ b ∈ T.place p.val u, octic (1-b.radius) = 0 from hh _ (T.choice_spec p)
  rintro ⟨x,y,z⟩ hu
  rcases root_at hs hu.2 with e|e|e
  · exact ⟨T.corner p.val.1 x,by simp [Frame.place],by simpa [Frame.corner] using e⟩
  · exact ⟨T.corner p.val.2.1 y,by simp [Frame.place],by simpa [Frame.corner] using e⟩
  exact ⟨T.corner p.val.2.2 z,by simp [Frame.place],by simpa [Frame.corner] using e⟩

theorem root_of_inclusive (S : T.Inclusive) :
    ∃ b ∈ S.val, octic (1-b.radius) = 0 := by
  obtain ⟨p,rfl⟩ := T.full_surjective S
  rcases p with p|e
  · exact root_of_strict (T.assign p)
  exact ((separation (show e.val.1 < e.val.2 from e.property.1).ne).ne' e.property.2).elim

end Disphenoid
end Steiner
