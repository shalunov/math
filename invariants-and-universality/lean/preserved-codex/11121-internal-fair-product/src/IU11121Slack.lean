import IU11121Budget
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

def debit (V : ZFCModel.{0}) : N V := allowance V + 1

theorem precision_loss (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (hd : 0 < D) (hl : 0 < L) (no : ¬ V.mem (frac (idx V x D+1+1) D) y) :
    idx V y L*D ≤ (idx V x L+1)*D + (1+1)*L := by
  have h : idx V y L*D ≤ (idx V x D+1+1)*L := by
    apply le_of_not_gt
    exact fun lt => no (fraction_lower cy (next_pos _) hd hl lt)
  have k : idx V x D*L ≤ (idx V x L+1)*D := by
    rcases below_grid cx hd with e|m
    · rw [e,zero_mul]; exact N.nonneg _
    · exact fraction_bound cx hd hl m
  apply h.trans
  rw [add_assoc,add_mul]
  exact add_le_add_left k _

include P

theorem Data.envelopes (mp : V.Map p V.omega b) (hm : 0 < M) :
    ∃ w, V.Map w V.omega b ∧
      (∀ i : N V, V.sub (V.app p i.val) (V.app w i.val) ∧
        ∀ l : N V, 0 < l → cost V g (V.app w i.val) l * precision M i ≤
          (cost V g (V.app p i.val) l+1)*precision M i + (1+1)*l) ∧
      ∃ v, ArrayOf V v c ∧ ∀ i, V.mem i V.omega →
        Inc V.toSets (V.app v i) ∧ UnionSeq V.toSets (V.app v i) (V.app w i) := by
  obtain ⟨r,z,mr,eq⟩ := P.requests mp hm
  have req (i : N V) : ∃ q, PosRat V.toSets q ∧ PosRat V.toSets (V.app r i.val) ∧
      RatLT V.toSets q (V.app r i.val) ∧ ¬ V.mem q (V.app g (V.app p i.val)) := by
    rw [eq]
    let d := precision M i
    let n := cost V g (V.app p i.val) d
    have hd := prec_pos hm i
    exact ⟨_,positive (next_pos n) hd,positive (next_pos (n+1)) hd,
      (frac_lt hd hd).mpr (times_lt (plus_incr (n+1) N.one_pos) hd),
      over_grid (P.cut (mp.2 _ i.num).1) hd⟩
  obtain ⟨w,mw,cov,ar⟩ := simultaneous_approx P.alg P.led P.ext mp mr (fun i hi => req ⟨i,hi⟩)
  refine ⟨w,mw,?_,ar⟩
  intro i
  obtain ⟨_,s,no⟩ := cov _ i.num
  rw [eq] at no
  exact ⟨s,fun _ hl => precision_loss (P.cut (mp.2 _ i.num).1) (P.cut (mw.2 _ i.num).1)
    (prec_pos hm i) hl no⟩

end
end IU11121.ProductSpace

