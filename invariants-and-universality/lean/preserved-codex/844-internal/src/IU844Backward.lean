import IU844Stage
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


/-- Finiteness here is only finiteness inside M. -/
theorem stages (tb : Two b) (sch : WordSchedule A μ) (mp : Maps p K.val Y)
    (fy : FuncSpace l.val b Y) (fw : FuncSpace N.val b W)
    (dp : 0 < D) (bound : rad l ≤ N) (R : M) :
    WordStage N D l K R p μ Y b W 0 := by
  let P := Stage A.w (pow2 N).val D.val R p μ l.val Y b K.val W
  have defP : Internal₁ P := FO.stage _ _ _ _ _ _ _ _ _ _ _
  have iff : ∀ n, WordStage N D l K R p μ Y b W n ↔ P n.val :=
    stage_iff N D l K R p μ Y b W
  by_contra h
  obtain ⟨E,he⟩ := A.zf.sep (fun i => ¬ P i) (l+1).val (by repeat' first | apply defP | in_step)
  have ne : InhabitedSet E :=
    ⟨_,(he _).2 ⟨Num.lt_succ.mpr (Num.nonneg l),fun c => h ((iff 0).2 c)⟩⟩
  obtain ⟨i,ie,mi⟩ := A.zf.greatest A.hw (l+1).mem (X := E) (fun j hj => ((he j).1 hj).1) ne
  obtain ⟨il,bad⟩ := (he i).1 ie
  let n : Num A := ⟨i,A.zf.natSub A.hw (l+1).mem i il⟩
  have nl : n ≤ l := Num.lt_succ.mp il
  apply bad
  apply (iff n).1
  rcases nl.eq_or_lt with eq|lt
  · rw [eq]
    intro s J T j S ms js ma _ _ sj st ok
    exact Output.terminal (K := K) mp fy js ms ma sj st ok R μ
  · refine WordStage.back tb sch mp fy fw dp bound lt ((iff (n+1)).2 ?_)
    by_contra c
    have ng : n+1 ≤ n := mi _ ((he _).2 ⟨Num.lt_succ.mpr (Num.succ_le.mpr lt),c⟩)
    exact not_le_of_gt (Num.succ_lt n) ng

theorem initial_enough (N K : Num A) (one : 1 ≤ N) :
    Enough N (K+K) (rad 0) K (pow2 N) := by
  obtain ⟨m,e⟩ := Num.exists_plus one
  rw [e,add_comm (1 : Num A),pow2_next]
  have hz : rad (0 : Num A) = 0+1 := by unfold rad; rw [add_zero]
  refine ⟨pow2 m,?_,?_⟩
  · rw [hz,pow2_next,pow2_zero,mul_add,mul_one,pow2_next]
  · rw [pow2_next,mul_comm (pow2 m + pow2 m)]
    simp only [mul_add,add_mul,le_refl]

end IU844
