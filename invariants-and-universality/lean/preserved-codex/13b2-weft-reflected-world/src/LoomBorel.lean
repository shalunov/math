import LoomRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

theorem lit_equation (w : Circuit V A L R f) (h : RowTruth V A L K X)
    (a : V.mem i A) (m : V.mem t (C V)) :
    Lit V A L K t i ↔ (¬∃ n, V.mem n t ∧ V.atPair K i n) ∧
      ¬∃ j, V.mem j A ∧ V.atPair L i j ∧ V.mem t (V.app X j) := by
  obtain ⟨F,q,v⟩ := solved w K t
  refine ((and_iff_right a).symm.trans ((v _).symm.trans (q.2 _ a))).trans ?_
  refine and_congr_right fun _ => not_congr (exists_congr fun j =>
    and_congr_right fun k => and_congr_right fun _ => ?_)
  exact (v _).trans ((and_iff_right k).trans ((and_iff_right m).symm.trans (h.2 _ k _).symm))

theorem sigma_node (w : Circuit V A L R f) (h : RowTruth V A L K X)
    (s : SigmaC V S) (a : V.mem i A)
    (u : ∀ j, V.mem j A → V.atPair L i j → V.mem (V.app X j) S) : V.mem (V.app X i) S := by
  obtain ⟨B,b,d⟩ := sigma_children w h s u
  obtain ⟨D,j,q⟩ := (event_hit (V := V) (fun n => V.atPair K i n)
    (V.cut V.omega (push K (V.env i)) (fun e => V.atPair (e 1) (e 2) (e 0)) (by int16410))).neg
  obtain ⟨H,k⟩ := V.cut (C V) (V.env B) (fun e => ¬ V.mem (e 0) (e 1)) (by int16410)
  change ∀ z, V.mem z H ↔ V.mem z (C V) ∧ ¬ V.mem z B at k
  apply s.2.2.2.1 _ _ _ (j.2 _ s) (s.2.2.1 _ _ b k)
  intro x
  rw [h.2 _ a,k,d]
  by_cases r : V.mem x (C V)
  · rw [and_iff_right r,and_iff_right r,q _ r,lit_equation w h a r]
  exact iff_of_false (fun z => r z.1) (fun z => r z.2.1)

theorem borel_circuit (w : Circuit V A L R f) (K : V.obj) (a : V.mem i A) :
    Event V (fun t => Lit V A L K t i) := by
  obtain ⟨X,h⟩ := truth_rows V A L K
  refine ⟨_,⟨(V.laws.power_spec _ _).mp (h.1.2 _ a).1,?_⟩,fun _ m =>
    (h.2 _ a _).trans (and_iff_right m)⟩
  intro S s
  obtain ⟨D,d⟩ := V.cut A (push X (V.env S)) (fun e =>
    ∃ y, V.atPair (e 1) (e 0) y ∧ ¬ V.mem y (e 2)) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x A ∧ ∃ y, V.atPair X x y ∧ ¬ V.mem y S at d
  apply Classical.byContradiction
  intro n
  obtain ⟨z,m,v⟩ := bottom w (S := D) (fun _ l => ((d _).mp l).1)
    ((d _).mpr ⟨a,_,(h.1.2 _ a).2,n⟩)
  obtain ⟨z₀,y,b,p⟩ := (d _).mp m
  apply p
  rw [← map_at h.1 b]
  exact sigma_node w h s z₀ fun _ i r => Classical.byContradiction fun q =>
    v _ i r ((d _).mpr ⟨i,_,(h.1.2 _ i).2,q⟩)

end IU13B2.Dyadic.InternalTree.Loom
