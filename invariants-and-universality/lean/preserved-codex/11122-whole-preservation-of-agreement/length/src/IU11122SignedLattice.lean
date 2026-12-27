import IU11122SignedBudgetReduction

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

/-- The raw signed representative of (A-B)/D. Zero always uses the plus tag. -/
def Tick (A B D : N V) (q : V.obj) :=
  (∃ k, B+k=A ∧ q = plusQ k D) ∨ (∃ k, 0 < k ∧ A+k=B ∧ q = minusQ k D)

theorem tick_exists (A B D : N V) : ∃ q, Tick A B D q := by
  rcases le_or_gt B A with h|h
  · obtain ⟨k,e⟩ := gap h
    exact ⟨_,.inl ⟨k,e,rfl⟩⟩
  obtain ⟨k,e⟩ := gap h.le
  have pos : 0 < k := (N.nonneg _).lt_of_ne (by
    intro z
    rw [← z,add_zero] at e
    exact h.ne e)
  exact ⟨_,.inr ⟨k,pos,e,rfl⟩⟩

theorem tick_unique (a : Tick A B D q) (b : Tick A B D r) : q=r := by
  rcases a with ⟨k,h,rfl⟩|⟨k,pk,h,rfl⟩ <;> rcases b with ⟨l,t,rfl⟩|⟨l,pl,t,rfl⟩
  · rw [add_left_cancel (h.trans t.symm)]
  · exact ((plus_incr A pl).not_ge (t.le.trans ((le_add_of_nonneg_right (N.nonneg k)).trans h.le))).elim
  · have ba : B ≤ A := (le_add_of_nonneg_right (N.nonneg l)).trans t.le
    exact ((plus_incr A pk).not_ge (h.le.trans ba)).elim
  rw [add_left_cancel (h.trans t.symm)]

theorem tick_signed (hd : 0 < D) (a : Tick A B D q) : SignedQ V q := by
  rcases a with ⟨k,_,rfl⟩|⟨k,pk,_,rfl⟩
  · exact sign_plus _ hd
  exact sign_minus pk hd

theorem tick_of_signed (sq : SignedQ V q) :
    ∃ a b d : N V, 0 < d ∧ Tick a b d q := by
  obtain ⟨a,d,hd,rfl|⟨ha,rfl⟩⟩ := sq
  · exact ⟨a,0,d,hd,.inl ⟨a,zero_add _,rfl⟩⟩
  exact ⟨0,a,d,hd,.inr ⟨a,ha,zero_add _,rfl⟩⟩

theorem tick_lt (hd : 0 < D) (hg : 0 < G)
    (a : Tick A B D q) (b : Tick E F G r) :
    LessQ V q r ↔ A*G+F*D < E*D+B*G := by
  rw [lessQ_iff,and_iff_right (tick_signed hd a),and_iff_right (tick_signed hg b)]
  rcases a with ⟨k,h,rfl⟩|⟨k,pk,h,rfl⟩ <;> rcases b with ⟨l,t,rfl⟩|⟨l,pl,t,rfl⟩
  · rw [lt_pp hd hg,← h,← t]
    rw [show (B+k)*G+F*D = B*G+F*D+k*G by ring,
        show (F+l)*D+B*G = B*G+F*D+l*D by ring,add_lt_add_iff_left]
  · apply iff_of_false (not_lt_pm _ _ _ _)
    rw [← h,← t]
    exact fun lt => lt.not_ge (by
      rw [show (B+k)*G+(E+l)*D = E*D+B*G+(k*G+l*D) by ring]
      exact le_add_of_nonneg_right (N.nonneg _))
  · apply iff_of_true (lt_mp _ _ _ _)
    rw [← h,← t,show (F+l)*D+(A+k)*G = A*G+F*D+(l*D+k*G) by ring]
    exact plus_incr _ (add_pos_of_nonneg_of_pos (N.nonneg _) (times_pos pk hg))
  rw [lt_mm hd hg,← h,← t]
  rw [show A*G+(E+l)*D = A*G+E*D+l*D by ring,
      show E*D+(A+k)*G = A*G+E*D+k*G by ring,add_lt_add_iff_left]

def BoxTick (B D A : N V) (q : V.obj) := Tick A (B*D) D q

theorem box_tick_lt (hd : 0 < D) (hg : 0 < G)
    (a : BoxTick B D A q) (b : BoxTick B G E r) :
    LessQ V q r ↔ A*G < E*D := by
  rw [tick_lt hd hg a b,mul_right_comm B G D,add_lt_add_iff_right]

theorem tick_down (cut : SignedCut V y) (sl : SignedQ V l) (sr : SignedQ V r)
    (le : ¬ LessQ V r l) (m : V.mem r y) : V.mem l y :=
  Classical.byContradiction fun no => le (lessQ_iff.mpr ⟨sr,sl,signed_cross cut m sl no⟩)

end
end IU11122
