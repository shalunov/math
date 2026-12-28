import IU13BDownUniverse

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

open IU16410.CohenRealization IU13B1.Large

theorem absolute (p : Paired M T) (φ : Formula) (b : Bounds M φ T T)
    (a : Nat → M.obj) (m : ∀ i, M.mem (a i) T) :
    Sat M T M.mem a φ ↔ φ.holds M.mem a := by
  induction φ generalizing a with
  | eq _ _ => exact Iff.rfl
  | mem _ _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp _ _ f g => exact imp_congr (f b.1 a m) (g b.2 a m)
  | all φ h =>
    rw [Sat,Formula.holds]
    have ih (x) (hx : M.mem x T) := h b.1 (push x a) (by rintro (_|n); exact hx; exact m n)
    refine ⟨?_,fun u x hx => (ih x hx).mpr (u x)⟩
    intro u x
    apply Classical.byContradiction
    intro bad
    obtain ⟨q,hq,z⟩ := tuple p (width φ) a m
    have r : Miss M φ q x := ⟨_,rfl,fun l => bad ((holds_iff φ (fits_push z x)).mp l)⟩
    obtain ⟨y,hy,_,rfl,no⟩ := b.2 q hq ⟨x,r⟩
    exact no ((holds_iff φ (fits_push z y)).mpr ((ih _ hy).mp (u y hy)))

/-- Reflection of a fixed formula to a countable transitive candidate,
inside the original model, with all three real parameters unchanged. -/
theorem downward (φ : Formula) (hw : real M w) (hx : real M x) (hy : real M y)
    (h : φ.holds M.mem (push x (push y (M.env w)))) : CandidateTruth M φ w x y := by
  obtain ⟨A,l,r⟩ := together M M.omega (M.power M.omega)
  obtain ⟨T,k,t,p,b⟩ := universe_set M φ A
  have i := k _ (r _ hx)
  have j := k _ (r _ hy)
  have u := k _ (r _ hw)
  exact reflect t p (fun _ m => k _ (l _ m)) i j u hx hy hw φ
    ((absolute p φ b _ (by rintro (_|_|n); exact i; exact j; exact u)).mpr h)

/-- Every such formula has an internal existential-universal open
matrix containing its true instances. A hit gives a genuine transitive
interpretation and in general need not be true in the full model. -/
theorem candidate_matrix (top : ∀ P, M.mem P T ↔ CantorOpen M P)
    (c : Generated M (M.power M.omega) T C) (φ : Formula) (hw : real M w) :
    ∃ S, OpenMatrix M S ∧ ∀ x y, real M x → real M y →
      let H := ∃ a, M.Map a M.omega M.omega ∧ ∀ b, M.Map b M.omega M.omega → matrix M S x y a b
      (φ.holds M.mem (push x (push y (M.env w))) → H) ∧ (H ↔ CandidateTruth M φ w x y) := by
  obtain ⟨S,o,l⟩ := projective top c φ hw
  exact ⟨S,o,fun x y hx hy =>
    ⟨fun q => (l x y hx hy).mp (downward φ hw hx hy q),(l x y hx hy).symm⟩⟩

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
