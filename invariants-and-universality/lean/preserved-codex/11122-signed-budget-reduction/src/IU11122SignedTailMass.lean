import IU11122LusinPositivePiece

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

/-- The two far tails have charges bounded by 1/(2(1+m)).
The closed lower ray includes its endpoint, the strict upper ray does not. -/
theorem signed_tail_mass (law : SignedRayLaw V S c η) (hm : 0 < M) :
    ∃ l r, V.mem l c ∧ V.mem r c ∧
      (∀ y, V.mem y l ↔ V.mem y S ∧ ¬ V.mem (minusQ M 1) y) ∧
      (∀ y, V.mem y r ↔ V.mem y S ∧ V.mem (plusQ M 1) y) ∧
      Weight 1 (denomQ M 1) (V.app η l) ∧ Weight 1 (denomQ M 1) (V.app η r) := by
  have hd := pos_den M N.one_pos
  obtain ⟨l,ml,rl,wl⟩ := ray_exact_weight law (rise_minus hm N.one_pos).bridge hd
  obtain ⟨a,ma,ra,wa⟩ := ray_exact_weight law (rise_plus M N.one_pos).bridge hd
  obtain ⟨r,dr⟩ := difference V.laws S a
  have mr := law.1.1.2.2.1 _ _ _ law.1.1.2.1 ma dr
  refine ⟨l,r,ml,mr,rl,?_,wl,?_⟩
  · intro y
    rw [dr,ra]
    tauto
  have add := law.1.2.2.2.2.2.1 _ _ _ ma mr (fun z za zr => ((dr z).mp zr).2 za)
    (show UnionOf V.toSets a r S from by
      intro z
      rw [dr,ra]
      tauto)
  obtain ⟨t,wt⟩ := low_set 1 (denomQ M 1)
  have ws : Weight ((1+M+M)+1) (denomQ M 1) (V.app η S) := by
    have w : Weight 1 1 (V.app η S) := law.1.2.2.2.2.1
    have k := (weight_scale N.one_pos hd).mpr w
    rw [one_mul] at k
    rw [show (1+M+M)+1 = denomQ M 1 from by unfold denomQ; ring]
    exact k
  rw [cut_add_cancel_left (weight_cut hd wa) (law.1.2.2.1 _ mr)
    (weight_cut hd wt) (weight_cut hd ws) add (weight_add hd wa wt ws)]
  exact wt

theorem tail_small (hm : 0 < M) (wt : Weight 1 (denomQ M 1) u) :
    ¬ V.mem (frac 1 (M+M)) u := by
  intro bad
  have lt := (frac_lt (A := 1) (C := 1) (double_pos hm) (pos_den M N.one_pos)).mp
    ((wt _).mp bad).2
  rw [one_mul,one_mul] at lt
  have le : M ≤ 1+M := le_add_of_nonneg_left (N.nonneg _)
  exact lt.not_ge (add_le_add le le)

def SignedBox (V : ZFCModel.{0}) (M : N V) (y : V.obj) :=
  (∀ s, LessQ V s (minusQ M 1) → V.mem s y) ∧ ¬ V.mem (plusQ M 1) y

theorem open_tails (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (hm : 0 < M) :
    ∃ e, V.mem e c ∧ OpenOnLine V S e ∧ Small V η e M.val ∧
      ∀ y, V.mem y S → (¬ V.mem y e ↔ SignedBox V M y) := by
  obtain ⟨l,r,ml,mr,rl,rr,wl,wr⟩ := signed_tail_mass law hm
  obtain ⟨v,mv,ov,rv⟩ := strict_upper_event hs rc (minusQ M 1)
  have ord : OpenOnLine V S r := by
    intro y sy ry
    have cut := (hs _).mp sy
    obtain ⟨q,h⟩ := upper_test_exists cut
    have tst : OpenTest V (plusQ M 1) q y := ⟨((rr _).mp ry).2,h⟩
    exact ⟨_,_,ordered_window cut tst,tst,fun z sz hit => (rr _).mpr ⟨sz,hit.1⟩⟩
  have sub : V.sub v l := by
    intro y my
    obtain ⟨sy,s,lt,no⟩ := (rv _).mp my
    obtain ⟨sq,_,ord⟩ := lessQ_iff.mp lt
    exact (rl _).mpr ⟨sy,fun hit => no (((hs _).mp sy).2.2.2 _ _ sq hit ord)⟩
  obtain ⟨e,me,un⟩ := prefix_event_pair rc.1 mv mr
  refine ⟨e,me,open_line_pair ov ord un,small_cup law.1 mv mr un hm
    (small_lower law.1 mv ml sub (tail_small hm wl)) (tail_small hm wr),?_⟩
  intro y sy
  rw [un,rv,rr,and_iff_right sy,and_iff_right sy,not_or]
  exact and_congr ⟨fun n s lt => Classical.byContradiction fun no => n ⟨s,lt,no⟩,
    fun h ⟨s,lt,no⟩ => no (h _ lt)⟩ Iff.rfl

end
end IU11122
