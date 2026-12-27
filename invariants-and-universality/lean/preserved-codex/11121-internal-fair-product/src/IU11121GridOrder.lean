import IU11121Grid
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

theorem frac_pos_left (pr : PosRat V.toSets (frac A B)) : 0 < A := by
  obtain ⟨_,_,r,h⟩ := pr
  exact N.pos.mpr (fun e => h ((decompose r).1.symm.trans e))

theorem below_grid (cx : Cut V.toSets x) (hm : 0 < M) : idx V x M = 0 ∨ V.mem (frac (idx V x M) M) x :=
  (idx_spec cx hm).2.1.imp_left N.ext

theorem over_grid (cx : Cut V.toSets x) (hm : 0 < M) : ¬ V.mem (frac (idx V x M+1) M) x := by
  unfold frac
  rw [next_val]
  exact (idx_spec cx hm).2.2

theorem fraction_lower (cx : Cut V.toSets x) (ha : 0 < A) (hb : 0 < B)
    (hm : 0 < M) (l : A*M < idx V x M*B) : V.mem (frac A B) x := by
  rcases below_grid cx hm with e|h
  · rw [e,zero_mul] at l
    exact (l.not_ge (N.nonneg _)).elim
  · exact cx.2.2 _ _ (positive ha hb) h ((frac_lt hb hm).mpr l)

theorem fraction_bound (cx : Cut V.toSets x) (hb : 0 < B) (hm : 0 < M)
    (h : V.mem (frac A B) x) : A*M ≤ (idx V x M+1)*B :=
  le_of_not_gt fun l => over_grid cx hm (cx.2.2 _ _ (positive (next_pos _) hm) h ((frac_lt hm hb).mpr l))

theorem below_max (cx : Cut V.toSets x) (hm : 0 < M) (h : V.mem (frac A M) x) : A ≤ idx V x M := by
  apply le_of_not_gt
  intro l
  rcases (step_le.mpr l).eq_or_lt with e|e
  · exact over_grid cx hm (e.symm ▸ h)
  · exact over_grid cx hm (cx.2.2 _ _ (positive (next_pos _) hm) h
      ((frac_lt hm hm).mpr (times_lt e hm)))

theorem idx_mono (cx : Cut V.toSets x) (cy : Cut V.toSets y) (hm : 0 < M)
    (s : V.sub x y) : idx V x M ≤ idx V y M := by
  rcases below_grid cx hm with e|h
  · rw [e]; exact N.nonneg _
  · exact below_max cy hm (s _ h)

theorem grid_eq (cx : Cut V.toSets x) (hm : 0 < M) (g : Grid V x M.val A.val) :
    A = idx V x M := by
  refine le_antisymm ?_ (le_of_not_gt fun l => ?_)
  · rcases g.2.1 with e|h
    · rw [show A = 0 from N.ext e]; exact N.nonneg _
    · exact below_max cx hm h
  have no : ¬ V.mem (frac (A+1) M) x := by unfold frac; rw [next_val]; exact g.2.2
  rcases (step_le.mpr l).eq_or_lt with eq|lt
  · rw [eq] at no
    exact no ((below_grid cx hm).resolve_left ((N.nonneg A).trans_lt l).ne')
  · exact no (fraction_lower cx (next_pos A) hm hm (times_lt lt hm))

theorem idx_zero (V : ZFCModel.{0}) {M : N V} (hm : 0 < M) (h : Cut V.toSets V.empty) :
    idx V V.empty M = 0 :=
  (below_grid h hm).resolve_right (V.laws.empty_spec _)

theorem rescale (cx : Cut V.toSets x) (hm : 0 < M) (hk : 0 < K) :
    idx V x M*K ≤ idx V x (M*K) + 1 ∧ idx V x (M*K) ≤ (idx V x M+1)*K := by
  have hp := times_pos hm hk
  constructor
  · rcases below_grid cx hm with e|h
    · rw [e,zero_mul]; exact N.nonneg _
    · have l := fraction_bound cx hm hp h
      rw [← mul_assoc,mul_right_comm _ M K] at l
      exact le_of_not_gt (fun t => (times_lt t hm).not_ge l)
  · rcases below_grid cx hp with e|h
    · rw [e]; exact N.nonneg _
    · have l := fraction_bound cx hp hm h
      rw [← mul_assoc,mul_right_comm _ M K] at l
      exact le_of_not_gt (fun t => (times_lt t hm).not_ge l)

theorem gap_scale (l : A < B) (k : N V) : A*(k+1)+k < B*(k+1) := by
  have h := mul_le_mul_of_nonneg_right (step_le.mpr l) (next_pos k).le
  rw [add_mul,one_mul] at h
  exact lt_of_lt_of_le (add_lt_add_right (plus_incr k N.one_pos) _) h

end
end IU11121.ProductSpace

