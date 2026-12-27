import IU11122LengthOuterPreservation

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem cut_total (cx : SignedCut V x) (cy : SignedCut V y) : V.sub x y ∨ V.sub y x := by
  rcases signed_trichotomy cx cy with h|rfl|h
  · exact .inl h.1
  · exact .inl fun _ m => m
  exact .inr h.1

theorem cut_chain (s : V.sub x y) (t : V.sub y z) : V.sub x z := fun _ m => t _ (s _ m)

theorem cut_gap (notSub : ¬ V.sub y x) : ∃ q, V.mem q y ∧ ¬V.mem q x := by
  by_contra h
  exact notSub (fun q m => Classical.byContradiction fun n => h ⟨q,m,n⟩)

theorem cut_round (cy : SignedCut V y) (m : V.mem q y) : ∃ r, V.mem r y ∧ LessQ V q r := by
  obtain ⟨sq,r,mr,lt⟩ := cy.2.2.1 _ m
  exact ⟨_,mr,lessQ_iff.mpr ⟨sq,(cy.2.2.1 _ mr).1,lt⟩⟩

theorem cut_below (cx : SignedCut V x) (lt : LessQ V p q) (m : V.mem q x) : V.mem p x :=
  cx.2.2.2 _ _ (lessQ_iff.mp lt).1 m (lessQ_iff.mp lt).2.2

theorem cut_cross (cx : SignedCut V x) (mp : V.mem p x) (sq : SignedQ V q) (nq : ¬V.mem q x) :
    LessQ V p q :=
  lessQ_iff.mpr ⟨(cx.2.2.1 _ mp).1,sq,signed_cross cx mp sq nq⟩

def UnderCode (V : ZFCModel.{0}) (x q : V.obj) :=
  ∃ r, LessQ V r q ∧ ¬V.mem r x

theorem dUnderCode (V : ZFCModel.{0}) (x q : Nat) :
    V.D (fun s => UnderCode V (s x) (s q)) :=
  D.some ((dLessQ V 0 (q+1)).both (D.neg (D.atom V 0 (x+1))))

theorem UnderCode.no (h : UnderCode V x q) (cx : SignedCut V x) : ¬V.mem q x := by
  obtain ⟨_,lt,n⟩ := h
  exact fun m => n (cut_below cx lt m)

theorem UnderCode.lower (h : UnderCode V x q) (le : V.sub y x) : UnderCode V y q := by
  obtain ⟨_,lt,n⟩ := h
  exact ⟨_,lt,fun m => n (le _ m)⟩

theorem UnderCode.raise (h : UnderCode V x q) (lt : LessQ V q r) : UnderCode V x r := by
  obtain ⟨_,a,n⟩ := h
  exact ⟨_,lessQ_trans a lt,n⟩

theorem gap_bands (cy : SignedCut V y) (strict : ¬V.sub y x) :
    ∃ l r, LessQ V l r ∧ ¬V.mem l x ∧ V.mem r y := by
  obtain ⟨l,ml,no⟩ := cut_gap strict
  obtain ⟨r,mr,lt⟩ := cut_round cy ml
  exact ⟨_,_,lt,no,mr⟩

theorem member_positive_side (cx : SignedCut V x) (hit : V.mem q x) :
    ∃ l r, OpenTest V l r x ∧ ∀ y, SignedCut V y → OpenTest V l r y → V.mem q y := by
  obtain ⟨r,a⟩ := upper_test_exists cx
  exact ⟨_,_,⟨hit,a⟩,fun _ _ h => h.1⟩

theorem member_negative_side (cx : SignedCut V x) (hit : UnderCode V x q) :
    ∃ l r, OpenTest V l r x ∧ ∀ y, SignedCut V y → OpenTest V l r y → UnderCode V y q := by
  obtain ⟨l,m⟩ := cx.1
  exact ⟨_,_,⟨m,hit⟩,fun _ _ h => h.2⟩

end
end IU11122
