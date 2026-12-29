import RR.ModelExtraction
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}} {B Z : Real M} {f g : Fn M}
variable {F : N M → N M → Prop} {n w h j : N M}
open Classical Computes Listing Consumer Chart Rounding Energy OpenMass
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

theorem score_dilate (p : SeqDef M F) (u : Inside f) (h n t : N M) :
    score F h n (fun i => stretch (f i) t) = stretch (score F h n f) t := by
  have s (x y : N M) : times x (stretch y t) = stretch (times x y) t := by
    rw [times_comm,times_scale,times_comm]
  have e (i : N M) : accum (weighted F (fun k => stretch (f k) t) i) h =
      stretch (accum (weighted F f i) h) t := by
    have v : Inside (weighted F f i) := graph_exists
      (weightedD p u (Num.const _) (Num.norm (V.root M)))
    rw [← accumulated v]
    apply congrArg (fun a => accum a h)
    funext k
    exact s _ _
  rw [score,score,s,stretch_add]
  have y := funext e
  rw [y,accumulated (weighted_rows p u _)]

/-- An internal dyadic lower approximation to the clipped tent on all
rational atoms. The value at the origin also covers the residual mass. -/
def Minorant (Z : Real M) (j n : N M) (f : Fn M) :=
  Inside f ∧ ∀ k a, a < f k → UnderBump Z (record (rational k)) j n a

theorem minorant_plateau (v : Brackets f) (j n : N M) :
    Minorant (record f) j n (mask_value f j n) :=
  ⟨mask_value_in v.inside _ _,fun _ _ l => value_below v l⟩

theorem bump_box (z : Coordinates Z) (p : Covered Z w j) (s : Minorant Z j n f)
    (k : N M) : f k ≤ stretch (flag w k) n := by
  rcases casesN (f k) with e|⟨x,e⟩
  · rw [e]; exact zle _
  have l := s.2 k x (by rw [e];exact next _)
  have v : flag w k = 1 := by
    apply ite_eq_left
    intro i h
    obtain ⟨_,u,t⟩ := p i h
    exact transfer z (coordinates (rational_brackets _)) u (bump_support l) t
  rw [v,e]
  exact Sle.mpr l.1

theorem bump_integral (z : Coordinates Z) (p : Covered Z w j) (s : Minorant Z j n f)
    (y : N M) :
    score (clipped (lo y) (height y)) (height y) (pow (width y)) f ≤
      stretch (payoff y w) n := by
  rw [payoff,← score_dilate (clippedD _ _) (flag_in _)]
  exact score_mono (clippedD _ _) s.1 (Radius.shift_inside (flag_in _) _) (bump_box z p s) _ _

/-- A single positive enumeration names upper certificates for the
integrals. Each successful program has a bound independent of all
precisions and radii. A single response to a certificate works for
every internal minorant at every denominator, including the plateau. -/
theorem positive_bump_names {o : Op M} {b : Real M}
    (v : FixedPoint (lawMap b o) g) (z : Coordinates Z)
    (low : Below (record g) Z) (high : ¬Below Z (record g)) :
    ∃ q : Op M,
      (∀ e t j, Hits q Z (cp (cp e t) j) ↔ Affordable Z (record g) e t j) ∧
      (∀ e t, ∃ j, Hits q Z (cp (cp e t) j)) ∧
      ∀ e, Hits o (record g) e → ∃ r, ∀ t j, Hits q Z (cp (cp e t) j) →
        ∃ y, y ≤ r ∧ Fires o (record g) e y ∧
          ∀ n f, Minorant Z j n f →
            stretch (score (clipped (lo (lo y)) (height (lo y))) (height (lo y))
              (pow (width (lo y))) f) t < stretch (pow (scale (lo y))) n := by
  obtain ⟨d,h⟩ := low
  obtain ⟨q,u⟩ := affordable_test d ident.left.left ident.left.right ident.right
  have a (e t j) : Hits q Z (cp (cp e t) j) ↔ Affordable Z (record g) e t j := by
    simp only [← u,h,lo_cp,hi_cp]
  refine ⟨q,a,fun e t => ?_,fun e s => ?_⟩
  · obtain ⟨w,p,m⟩ := positive_box v z high e t
    obtain ⟨j,c⟩ := covered_eventually z p
    exact ⟨j,(a _ _ _).mpr ⟨w,c,m⟩⟩
  obtain ⟨r,m⟩ := bounded_reply v s
  refine ⟨r,fun t j l => ?_⟩
  obtain ⟨w,c,p⟩ := (a e t j).mp l
  obtain ⟨y,k,r,h⟩ := m _ _ p
  refine ⟨y,k,r,fun n f i => ?_⟩
  apply llt (stretch_mono t (bump_integral z c i (lo y)))
  rw [stretch_swap]
  exact stretch_lt n h

end RR.Internal.Cubical
