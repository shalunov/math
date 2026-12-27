import IU11122RationalSpan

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

theorem negative_numerator (h : SignedQ V (minusQ A B)) : 0 < A := by
  obtain ⟨a,b,_,e|⟨ha,e⟩⟩ := h
  · exact ((tag_neq V).symm (ordered_inj (M := V) e).1).elim
  have eq : A = a := N.ext (ordered_inj (M := V) (ordered_inj (M := V) e).2).1
  rwa [eq]

theorem straight_span_bound (a b c d k : N V) :
    k*(b*d) ≤ k*((b+a)*(d+c)) :=
  mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right (N.nonneg a))
    (le_add_of_nonneg_right (N.nonneg c)) (N.nonneg d) (N.nonneg _)) (N.nonneg k)

theorem crossing_span_bound (a b c d : N V) :
    (a*d+c*b+(a*c+a*c))*(b*d) ≤ (a*d+c*b)*((b+a)*(d+c)) := by
  refine le_trans (le_add_of_nonneg_right
    (N.nonneg (a*d*(a*d)+c*b*(c*b)+(a*d+c*b)*(a*c)))) ?_
  exact le_of_eq (by ring)

theorem branch_charge (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (law : SignedRayLaw V S c η)
    (lt : LessQ V l r) (me : V.mem e c) (dec : OpenDecode V S (openPair V l r) e)
    (hb : 0 < B) (hd : 0 < D) (side : SpanBranch l r A B C D K) :
    ∃ j : N V, Weight (j*(1+1)) (denomQ A B * denomQ C D) (V.app η e) ∧
      K ≤ j ∧ j*(B*D) ≤ K*((B+A)*(D+C)) := by
  have h := decode_pair_iff.mp dec
  obtain ⟨sl,sr,_⟩ := lessQ_iff.mp lt
  rcases side with ⟨rfl,rfl,gap⟩|⟨rfl,rfl,gap⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨K,?_,le_rfl,straight_span_bound _ _ _ _ _⟩
    apply signed_open_weight hs law (rise_plus A hb).bridge (rise_plus C hd).bridge
      (pos_den A hb) (pos_den C hd) _ me h
    let base := (1+1)*(B*D+A*D+B*C+A*C+A*C)
    calc
      _ = base+(A*D+K)*(1+1) := by unfold base denomQ; ring
      _ = _ := by rw [gap]; unfold base denomQ; ring
  · refine ⟨K,?_,le_rfl,straight_span_bound _ _ _ _ _⟩
    apply signed_open_weight hs law (rise_minus (negative_numerator sl) hb).bridge
      (rise_minus (negative_numerator sr) hd).bridge (pos_den A hb) (pos_den C hd) _ me h
    calc
      _ = (B*D+(C*B+K))*(1+1) := by unfold denomQ; ring
      _ = _ := by rw [gap]; unfold denomQ; ring
  refine ⟨_,?_,le_add_of_nonneg_right (N.nonneg _),crossing_span_bound A B C D⟩
  apply signed_open_weight hs law (rise_minus (negative_numerator sl) hb).bridge
    (rise_plus C hd).bridge (pos_den A hb) (pos_den C hd) _ me h
  unfold denomQ
  ring

theorem weight_cross_bound (hb : 0 < B) (hd : 0 < D)
    (wa : Weight A B u) (wc : Weight C D v) (h : A*D ≤ C*B) :
    V.sub u v := by
  have w := (weight_scale hd hb).mpr wc
  rw [mul_comm D B] at w
  exact weight_mono h (times_pos hb hd) ((weight_scale hb hd).mpr wa) w

theorem box_factor (a b c d m : N V) (ha : a ≤ m*b) (hc : c ≤ m*d) :
    (b+a)*(d+c) ≤ b*d*((1+m)*(1+m)) := by
  have u : b+a ≤ b+m*b := by exact add_le_add_right ha _
  have v : d+c ≤ d+m*d := by exact add_le_add_right hc _
  exact (mul_le_mul u v (N.nonneg _) (N.nonneg _)).trans (le_of_eq (by ring))

/-- On the signed box [-m,m] the two displayed cuts are length divided
by 2(1+m)² and length divided by 2. No assumption on relative signs. -/
theorem signed_box_bounds (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (law : SignedRayLaw V S c η)
    (lt : LessQ V l r) (me : V.mem e c) (dec : OpenDecode V S (openPair V l r) e)
    (hb : 0 < B) (hd : 0 < D) (side : SpanBranch l r A B C D K)
    (ha : A ≤ M*B) (hc : C ≤ M*D) :
    ∃ u v, Weight K ((B*D)*(1+1)*((1+M)*(1+M))) u ∧
      Weight K ((B*D)*(1+1)) v ∧ V.sub u (V.app η e) ∧ V.sub (V.app η e) v := by
  obtain ⟨j,wm,lo,hi⟩ := branch_charge hs law lt me dec hb hd side
  have md := times_pos (pos_den A hb) (pos_den C hd)
  have pd := times_pos (times_pos hb hd) (double_pos N.one_pos)
  have pm : 0 < 1+M := add_pos_of_pos_of_nonneg N.one_pos (N.nonneg M)
  obtain ⟨u,wu⟩ := low_set K ((B*D)*(1+1)*((1+M)*(1+M)))
  obtain ⟨v,wv⟩ := low_set K ((B*D)*(1+1))
  refine ⟨u,v,wu,wv,weight_cross_bound (times_pos pd (times_pos pm pm)) md wu wm ?_,
    weight_cross_bound md pd wm wv ?_⟩
  · calc
      _ = K*((B+A)*(D+C))*((1+1)*(1+1)) := by unfold denomQ; ring
      _ ≤ j*(B*D*((1+M)*(1+M)))*((1+1)*(1+1)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul lo (box_factor _ _ _ _ _ ha hc)
          (N.nonneg _) (N.nonneg _)) (N.nonneg _)
      _ = _ := by ring
  calc
    _ = j*(B*D)*((1+1)*(1+1)) := by ring
    _ ≤ K*((B+A)*(D+C))*((1+1)*(1+1)) := mul_le_mul_of_nonneg_right hi (N.nonneg _)
    _ = _ := by unfold denomQ; ring

end
end IU11122
