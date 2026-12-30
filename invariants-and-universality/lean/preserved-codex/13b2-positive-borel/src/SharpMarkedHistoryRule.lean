import SharpMarkedHistorySyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {Step : V.obj → V.obj → Prop}

theorem sharp_history_rule_absolute (Z : SharpActualInnerZF V I)
    (s : Nat → V.obj) (sc : ∀ n, I (s n)) (a F x k : Nat)
    (step : ∀ b y, I b → I y →
      (sharpClassSat V.mem I (push y (push b s)) (sharpFNewSuccAt 0 (x+2) (k+2)) ↔ Step y (s x))) :
    sharpClassSat V.mem I s (sharpFNewHistoryRule a F x k) ↔
      relativeHistoryRule V Step (s a) (s F) (s x) := by
  let T := sharpClassSat V.mem I
  have suc (b : V.obj) (bc : I b) :
      T (push b s) (sharpBSucc (a+1) 0).compile ↔ s a = V.succ b :=
    ((sharpBSucc (a+1) 0).absolute I Z.transitive _ (sharp_inner_env_push sc bc)).trans
      (sharp_bsucc_sat _ _ _)
  have p (b y : V.obj) (bc : I b) (yc : I y) :
      T (push y (push b s)) (sharpBAtPair (F+2) 1 0).compile ↔ V.atPair (s F) b y :=
    ((sharpBAtPair (F+2) 1 0).absolute I Z.transitive _
      (sharp_inner_env_push (sharp_inner_env_push sc bc) yc)).trans (sharp_bat_pair_sat _ _ _ _)
  have q (b y : V.obj) (bc : I b) (yc : I y) :
      T (push y (push b s)) (sharpBSucc (a+2) 1).compile ↔ s a = V.succ b :=
    ((sharpBSucc (a+2) 1).absolute I Z.transitive _
      (sharp_inner_env_push (sharp_inner_env_push sc bc) yc)).trans (sharp_bsucc_sat _ _ _)
  unfold sharpFNewHistoryRule relativeHistoryRule
  rw [sharp_sat_and_class]
  refine and_congr ?_ ?_
  · change (∀ b, I b → ∀ y, I y → V.mem b (s a) → T (push y (push b s)) _ →
        T (push y (push b s)) _ → T (push y (push b s)) _) ↔ _
    exact ⟨fun h b y ba eq byF => by
      obtain ⟨bc,yc⟩ := sharp_inner_graph_fields Z (sc F) byF
      exact (step b y bc yc).mp (h b bc y yc ba ((q b y bc yc).mpr eq) ((p b y bc yc).mpr byF)),
      fun h b bc y yc ba eq byF => (step b y bc yc).mpr
        (h b y ba ((q b y bc yc).mp eq) ((p b y bc yc).mp byF))⟩
  · have isSucc :
        T s (sharpFEx (sharpFAnd (.mem 0 (a+1)) (sharpBSucc (a+1) 0).compile)) ↔
          ∃ b, V.mem b (s a) ∧ s a = V.succ b := by
      rw [show T = sharpClassSat V.mem I from rfl, sharp_sat_exist_class]
      exact ⟨fun ⟨b,bc,h⟩ => by
        rw [sharp_sat_and_class] at h
        have hr := (suc b bc).mp h.2
        exact ⟨b,h.1,hr⟩,
        fun ⟨b,ba,h⟩ => by
          have bc := Z.transitive _ _ (sc a) ba
          exact ⟨b,bc,(sharp_sat_and_class _ _ _ _ _).mpr ⟨ba,(suc b bc).mpr h⟩⟩⟩
    have cv (u : V.obj) (uc : I u) :
        T (push u s) (sharpFEx (sharpFEx (sharpFAnd (.mem 1 (a+3))
          (sharpFAnd (sharpBAtPair (F+3) 1 0).compile (.mem 2 0))))) ↔
          ∃ b y, V.mem b (s a) ∧ V.atPair (s F) b y ∧ V.mem u y := by
      simp only [T,sharp_sat_exist_class,sharp_sat_and_class]
      have rd (b y : V.obj) (bc : I b) (yc : I y) :
          T (push y (push b (push u s))) (sharpBAtPair (F+3) 1 0).compile ↔ V.atPair (s F) b y :=
        ((sharpBAtPair (F+3) 1 0).absolute I Z.transitive _
          (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push sc uc) bc) yc)).trans
          (sharp_bat_pair_sat _ _ _ _)
      exact ⟨fun ⟨b,bc,y,yc,ba,j,uy⟩ => ⟨b,y,ba,(rd b y bc yc).mp j,uy⟩,
        fun ⟨b,y,ba,j,uy⟩ => by
          obtain ⟨bc,yc⟩ := sharp_inner_graph_fields Z (sc F) j
          exact ⟨b,bc,y,yc,ba,(rd b y bc yc).mpr j,uy⟩⟩
    have lim :
        T s (.all (sharpFIff (.mem 0 (x+1))
          (sharpFEx (sharpFEx (sharpFAnd (.mem 1 (a+3))
            (sharpFAnd (sharpBAtPair (F+3) 1 0).compile (.mem 2 0))))))) ↔
        ∀ u, V.mem u (s x) ↔ ∃ b y, V.mem b (s a) ∧ V.atPair (s F) b y ∧ V.mem u y := by
      change (∀ u, I u → T (push u s) (sharpFIff (.mem 0 (x+1)) _)) ↔ _
      exact ⟨fun h u => ⟨fun ux => by
        have uc := Z.transitive _ _ (sc x) ux
        exact (cv u uc).mp (((sharp_class_iff _ _ _ _ _).mp (h u uc)).mp ux),
        fun v => by
          obtain ⟨b,y,ba,j,uy⟩ := v
          have uc := Z.transitive _ _ (sharp_inner_graph_fields Z (sc F) j).2 uy
          exact ((sharp_class_iff _ _ _ _ _).mp (h u uc)).mpr ((cv u uc).mpr ⟨b,y,ba,j,uy⟩)⟩,
        fun h u uc => (sharp_class_iff _ _ _ _ _).mpr ((h u).trans (cv u uc).symm)⟩
    change ((¬ T s _) → T s _) ↔ _
    exact imp_congr (not_congr isSucc) lim

end IU13B2.Dyadic.InternalTree.Loom
