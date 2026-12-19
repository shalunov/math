module
public import Drop8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {α β : Type} {n p : ℕ} {S : Set (Space n)} {f : Space n → ℝ}

/-- Finite unions, without any disjointness requirement. -/
inductive Pieces (P : Set α → Prop) : Set α → Prop
  | nil : Pieces P ∅
  | one {T} : P T → Pieces P T
  | join {T U} : Pieces P T → Pieces P U → Pieces P (T ∪ U)

theorem Pieces.substitute {P : Set α → Prop} {Q : Set β → Prop} {T : Set α}
    (h : Pieces P T) (g : Set α → Set β) (he : g ∅ = ∅)
    (hj : ∀ A B, g (A ∪ B) = g A ∪ g B)
    (hp : ∀ A, A ⊆ T → P A → Pieces Q (g A)) : Pieces Q (g T) := by
  induction h with
  | nil => rw [he]; exact .nil
  | one h => exact hp _ (Subset.refl _) h
  | join _ _ ha hb =>
    rw [hj]
    exact .join (ha fun A hs => hp A (hs.trans subset_union_left))
      (hb fun A hs => hp A (hs.trans subset_union_right))

theorem Pieces.refine {P Q : Set α → Prop} {T : Set α}
    (h : Pieces P T) (hp : ∀ A, A ⊆ T → P A → Pieces Q A) : Pieces Q T :=
  h.substitute id rfl (fun _ _ => rfl) hp

def Good (f : Space n → ℝ) (S : Set (Space n)) := Def S ∧ ContinuousOn f S

theorem partition_cont (u : Unary) (hs : Def S) (hf : Graph S f) (hd : DimLE p S) :
    Pieces (Good f) S := by
  induction p generalizing S with
  | _ =>
    have hb := failure_def hs hf
    have hl := failure_lower u hs hf hd
    have hsub : failure S f ⊆ S := fun _ h => h.1
    have hgood : Good f (S \ failure S f) := by
      refine ⟨Form.conj hs (Form.neg hb),?_⟩
      intro x hx
      have e : ContinuousWithinAt f S x := by_contra fun hn => hx.2 ⟨hx.1,hn⟩
      exact e.mono sdiff_subset
    have hsplit : S = (S \ failure S f) ∪ failure S f := (sdiff_union_of_subset hsub).symm
    rw [hsplit]
    refine .join (.one hgood) ?_
    first
    | rw [lower_zero hl]; exact .nil
    | exact ‹∀ {S : Set (Space n)}, Def S → Graph S f → _ → Pieces (Good f) S› hb
        (restrict_graph hf hb hsub) hl

theorem both_cont (u : Unary) {g : Space n → ℝ} (hs : Def S)
    (hf : Graph S f) (hg : Graph S g) :
    Pieces (fun T => Def T ∧ ContinuousOn f T ∧ ContinuousOn g T) S := by
  apply (partition_cont u hs hf (ambient S)).refine
  rintro T hT ⟨ht,hf'⟩
  apply (partition_cont u ht (restrict_graph hg ht hT) (ambient T)).refine
  exact fun A ha h => .one ⟨h.1,hf'.mono ha,h.2⟩

end EAC.ResultI.Count.HP.Local
end
