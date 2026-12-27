import RoundedPair16410

/-! Full-domain finiteness and arbitrarily cheap diagonal pairs, proved
by closure of an actual definable subset in the normalized group. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {U L R : GroupCode M}
variable {Q f g d e F x y : M.obj}

def Reach (U : GroupCode M) (F x : M.obj) : Prop :=
  (∃ q : Radius M, q.small F U.id x) ∧ ∀ q : Radius M, q.small F x x

theorem reach_set (U : GroupCode M) (F : M.obj) :
    ∃ X, ∀ x, M.mem x X ↔ M.mem x U.carrier ∧ Reach U F x := by
  obtain ⟨X,k⟩ := M.cut U.carrier (push M.omega (push M.empty (push F (M.env U.id))))
    (fun s => (∃ a b, IsRadius M (s 1) (s 2) a b ∧ CutTest M (s 3) (s 4) (s 0) a b) ∧
      ∀ a b, IsRadius M (s 1) (s 2) a b → CutTest M (s 3) (s 0) (s 0) a b)
    (by repeat first | apply dIsRadius | apply dCutTest | apply D.imp | apply D.every | apply D.both | apply D.some)
  refine ⟨X,?_⟩
  intro x
  rw [k]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨a,b,h,v⟩,k⟩
    exact ⟨⟨actual_radius h,(cut_test_iff (actual_radius h) _ _ _).mp v⟩,
      fun q => (cut_test_iff q _ _ _).mp (k _ _ (radius_valid q))⟩
  · rintro ⟨⟨q,h⟩,l⟩
    exact ⟨⟨_,_,radius_valid q,(cut_test_iff q _ _ _).mpr h⟩,
      fun _ _ v => (cut_test_iff (actual_radius v) _ _ _).mpr (l _)⟩

theorem PairGraph.reach_left (P : PairGraph U Q L.carrier R.carrier f g d e M.empty F)
    (I : LiteralInclusion L U f) (D : MetricCuts L d) (hx : M.mem x L.carrier) :
    Reach U F x := by
  obtain ⟨q,h⟩ := D.finite _ _ L.unit_mem hx
  refine ⟨⟨q,?_⟩,?_⟩
  · simpa only [I.embed.1.2.1,I.read x hx] using P.left I.embed L.unit_mem hx h
  · intro u
    simpa only [I.read x hx] using P.left I.embed hx hx (D.diag _ hx u)

theorem PairGraph.reach_right (P : PairGraph U Q L.carrier R.carrier f g d e M.empty F)
    (I : LiteralInclusion R U g) (D : MetricCuts R e) (hx : M.mem x R.carrier) :
    Reach U F x := by
  obtain ⟨q,h⟩ := D.finite _ _ R.unit_mem hx
  refine ⟨⟨q,?_⟩,?_⟩
  · simpa only [I.embed.1.2.1,I.read x hx] using P.right I.embed R.unit_mem hx h
  · intro u
    simpa only [I.read x hx] using P.right I.embed hx hx (D.diag _ hx u)

theorem PairGraph.reach_mul (P : PairGraph U Q L.carrier R.carrier f g d e M.empty F)
    (D : MetricCuts L d) (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    (a : Reach U F x) (b : Reach U F y) : Reach U F (U.prod x y) := by
  obtain ⟨⟨u,h⟩,s⟩ := a
  obtain ⟨⟨v,k⟩,t⟩ := b
  obtain ⟨w,add⟩ := radius_sum_exists u v
  have unit : U.prod U.id U.id = U.id := (U.unit_law _ U.unit_mem).1
  refine ⟨⟨w,unit ▸ P.compose U.unit_mem hx U.unit_mem hy add h k⟩,?_⟩
  intro q
  obtain ⟨r,le,no,_⟩ := D.rounded _ _ L.unit_mem L.unit_mem q (D.diag _ L.unit_mem q)
  obtain ⟨eps,c,sum,bound⟩ := radius_positive_slack q r le no
  have prod := product_mem U hx hy
  exact P.upper prod prod bound (P.compose hx hx hy hy sum (s r) (t eps))

theorem signed_pair_reach {A C D : M.obj} (T : SignedGroupChart M A)
    (S : SignedGroupChart M C) (V : SignedGroupChart M D)
    (cover : ∀ i, M.mem i A → M.mem i C ∨ M.mem i D)
    (P : PairGraph T.group Q S.group.carrier V.group.carrier f g d e M.empty F)
    (IL : LiteralInclusion S.group T.group f) (IR : LiteralInclusion V.group T.group g)
    (DL : MetricCuts S.group d) (DR : MetricCuts V.group e) :
    ∀ x, M.mem x T.group.carrier → Reach T.group F x := by
  obtain ⟨X,k⟩ := reach_set T.group F
  obtain ⟨q,_⟩ := DL.finite _ _ S.group.unit_mem S.group.unit_mem
  have all : M.sub T.group.carrier X := by
    apply signed_closure T ((k _).mpr ⟨T.group.unit_mem,⟨q,P.identity q⟩,P.identity⟩)
    intro w a l hw hX ha W tip
    have hm : M.mem (M.ordered M.one l) T.group.carrier :=
      (T.word_iff _).mpr (FreeWord.code_read.mpr
        ⟨M.laws.infinity.1.2 _ M.laws.infinity.1.1,W,FreeWord.singleton_reduced W⟩)
    have r : Reach T.group F (M.ordered M.one l) :=
      (signed_split_singleton S V T cover ha W tip).elim (P.reach_left IL DL) (P.reach_right IR DR)
    exact (k _).mpr ⟨product_mem T.group hw hm,P.reach_mul DL hw hm ((k _).mp hX).2 r⟩
  exact fun _ hx => ((k _).mp (all _ hx)).2

end IU16410.DouchaMixed
