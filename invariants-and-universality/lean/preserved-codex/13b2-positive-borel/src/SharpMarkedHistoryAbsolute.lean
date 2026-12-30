import SharpMarkedHistoryRule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {Step : V.obj → V.obj → Prop}

theorem sharp_history_absolute (Z : SharpActualInnerZF V I)
    (s : Nat → V.obj) (sc : ∀ n, I (s n)) (o : V.Ordinal (s 1))
    (step : ∀ d W a z b y, I y → I z →
      (sharpClassSat V.mem I (push y (push b (push z (push a (push W (push d s))))))
        (sharpFNewSuccAt 0 2 8) ↔ Step y z)) :
    sharpClassSat V.mem I s sharpFNewHistory ↔ relativeHistory V Step (s 1) (s 0) := by
  let T := sharpClassSat V.mem I
  let u (d W : V.obj) := push W (push d s)
  have one (d W : V.obj) (dc : I d) (wc : I W) :
      T (u d W) (sharpFAnd (sharpBSucc 1 3).compile
        (sharpFAnd (sharpBMap 2 1 0).compile
          (.all (.all (.imp (sharpBAtPair 4 1 0).compile (sharpFNewHistoryRule 1 4 0 6)))))) ↔
      d = V.succ (s 1) ∧ V.Map (s 0) d W ∧
        ∀ a z, V.atPair (s 0) a z → relativeHistoryRule V Step a (s 0) z := by
    have uc := sharp_inner_env_push (sharp_inner_env_push sc dc) wc
    change _ ↔ _
    have hs : T (u d W) (sharpBSucc 1 3).compile ↔ d = V.succ (s 1) :=
      ((sharpBSucc 1 3).absolute I Z.transitive _ uc).trans (sharp_bsucc_sat _ _ _)
    have hm : T (u d W) (sharpBMap 2 1 0).compile ↔ V.Map (s 0) d W :=
      ((sharpBMap 2 1 0).absolute I Z.transitive _ uc).trans (sharp_bmap_sat _ _ _ _)
    have rules :
        T (u d W) (.all (.all (.imp (sharpBAtPair 4 1 0).compile (sharpFNewHistoryRule 1 4 0 6)))) ↔
        ∀ a z, V.atPair (s 0) a z → relativeHistoryRule V Step a (s 0) z := by
      let v (a z : V.obj) := push z (push a (u d W))
      have pair (a z : V.obj) (ac : I a) (zc : I z) :
          T (v a z) (sharpBAtPair 4 1 0).compile ↔ V.atPair (s 0) a z :=
        ((sharpBAtPair 4 1 0).absolute I Z.transitive _
          (sharp_inner_env_push (sharp_inner_env_push uc ac) zc)).trans (sharp_bat_pair_sat _ _ _ _)
      have iffRule (a z : V.obj) (ac : I a) (zc : I z) :
          T (v a z) (sharpFNewHistoryRule 1 4 0 6) ↔ relativeHistoryRule V Step a (s 0) z :=
        sharp_history_rule_absolute Z _ (sharp_inner_env_push (sharp_inner_env_push uc ac) zc) _ _ _ _
          (fun b y _ yc => step d W a z b y yc zc)
      change (∀ a, I a → ∀ z, I z → T (v a z) _ → T (v a z) _) ↔ _
      exact ⟨fun h a z az => by
        obtain ⟨ac,zc⟩ := sharp_inner_graph_fields Z (sc 0) az
        exact (iffRule a z ac zc).mp (h a ac z zc ((pair a z ac zc).mpr az)),
        fun h a ac z zc az => (iffRule a z ac zc).mpr (h a z ((pair a z ac zc).mp az))⟩
    simp only [T,sharp_sat_and_class]
    exact and_congr hs (and_congr hm rules)
  unfold sharpFNewHistory relativeHistory
  simp only [sharp_sat_exist_class]
  refine ⟨fun ⟨d,dc,W,wc,h⟩ => ⟨d,W,(one d W dc wc).mp h⟩,?_⟩
  rintro ⟨_,W,rfl,map,rule⟩
  let F := s 0
  let d := V.succ (s 1)
  let W' := V.sUnion (V.sUnion F)
  have yRange (i y : V.obj) (e : V.atPair F i y) : V.mem y W' := by
    have yn : V.mem y (V.pair i y) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
    have mid : V.mem (V.pair i y) (V.sUnion F) := (V.laws.union_spec _ _).mpr
      ⟨V.ordered i y,e,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    exact (V.laws.union_spec _ _).mpr ⟨_,mid,yn⟩
  have dc := Z.ordinals _ (sharp_succ_ordinal o)
  have wc := Z.union _ (Z.union _ (sc 0))
  exact ⟨d,dc,W',wc,(one d W' dc wc).mpr ⟨rfl,
    ⟨map.1,fun i ir => ⟨yRange _ _ (map.2 _ ir).2,(map.2 _ ir).2⟩⟩,rule⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
