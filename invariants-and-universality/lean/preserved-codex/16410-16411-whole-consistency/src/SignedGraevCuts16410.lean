import PairReach16410

/-! The internal Graev upper cut on the signed union. Its witnesses
are exactly the mixed-column witnesses. Isometry on the two original
factors remains the separate non-shortening problem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {U L R : GroupCode M}
variable {Q f g d e F x y : M.obj}

theorem word_cancel_left (U : GroupCode M) {a x : M.obj}
    (ha : M.mem a U.carrier) (hx : M.mem x U.carrier) :
    U.prod (U.inverse a) (U.prod a x) = x := by
  have ia := inverse_mem U ha
  unfold GroupCode.prod
  rw [← U.assoc _ _ _ ia ha hx,GroupCode.inverse,(U.inv_law a ha).1,(U.unit_law x hx).1]

theorem word_cancel_right (U : GroupCode M) {a x : M.obj}
    (ha : M.mem a U.carrier) (hx : M.mem x U.carrier) :
    U.prod (U.prod x a) (U.inverse a) = x := by
  have ia := inverse_mem U ha
  unfold GroupCode.prod
  rw [U.assoc _ _ _ hx ha ia,GroupCode.inverse,(U.inv_law a ha).2,(U.unit_law x hx).2]

theorem word_cancel_inverse (U : GroupCode M) {a x : M.obj}
    (ha : M.mem a U.carrier) (hx : M.mem x U.carrier) :
    U.prod a (U.prod (U.inverse a) x) = x := by
  have ia := inverse_mem U ha
  unfold GroupCode.prod
  rw [← U.assoc _ _ _ ha ia hx,GroupCode.inverse,(U.inv_law a ha).2,(U.unit_law x hx).1]

theorem PairGraph.metric_cuts (P : PairGraph U Q L.carrier R.carrier f g d e M.empty F)
    (IL : Embedding L U f) (IR : Embedding R U g)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (reach : ∀ x, M.mem x U.carrier → Reach U F x) : MetricCuts U F := by
  have move (a x y) (ha : M.mem a U.carrier) (hx : M.mem x U.carrier)
      (hy : M.mem y U.carrier) (q : Radius M) (k : q.small F x y) :
      q.small F (U.prod a x) (U.prod a y) ∧ q.small F (U.prod x a) (U.prod y a) := by
    obtain ⟨r,le,no,h⟩ := P.rounded IL IR DL DR hx hy q k
    obtain ⟨t,s,sum,bound⟩ := radius_positive_slack q r le no
    obtain ⟨s',sum'⟩ := radius_sum_exists t r
    have top := exact_radius_compare_trans (price_swap sum' sum) bound
    have diag := (reach _ ha).2 t
    exact ⟨P.upper (product_mem U ha hx) (product_mem U ha hy) top (P.compose ha ha hx hy sum' diag h),
      P.upper (product_mem U hx ha) (product_mem U hy ha) bound (P.compose hx hy ha ha sum h diag)⟩
  have left (a x y) (ha : M.mem a U.carrier) (hx : M.mem x U.carrier)
      (hy : M.mem y U.carrier) (q : Radius M) :
      q.small F x y ↔ q.small F (U.prod a x) (U.prod a y) := by
    refine ⟨fun k => (move _ _ _ ha hx hy q k).1,?_⟩
    intro k
    have h := (move _ _ _ (inverse_mem U ha) (product_mem U ha hx) (product_mem U ha hy) q k).1
    rwa [word_cancel_left U ha hx,word_cancel_left U ha hy] at h
  refine ⟨?_,fun _ _ hx hy _ _ => P.upper hx hy,
    fun _ _ hx hy => P.rounded IL IR DL DR hx hy,fun _ hx => (reach _ hx).2,
    fun _ _ hx hy => P.symm DL DR hx hy,?_,left,?_⟩
  · intro x y hx hy
    obtain ⟨q,h⟩ := (reach _ (product_mem U (inverse_mem U hx) hy)).1
    have k := (left _ _ _ hx U.unit_mem (product_mem U (inverse_mem U hx) hy) q).mp h
    have xid : U.prod x U.id = x := (U.unit_law x hx).2
    rw [xid,word_cancel_inverse U hx hy] at k
    exact ⟨q,k⟩
  · intro x y z hx hy hz q r s sum e1 e2
    have iy := inverse_mem U hy
    have e3 := (left _ _ _ iy hy hz r).mp e2
    have zero : U.prod (U.inverse y) y = U.id := (U.inv_law y hy).1
    rw [zero] at e3
    have out := P.compose hx hy U.unit_mem (product_mem U iy hz) sum e1 e3
    have xid : U.prod x U.id = x := (U.unit_law x hx).2
    rwa [xid,word_cancel_inverse U hy hz] at out
  · intro a x y ha hx hy q
    refine ⟨fun k => (move _ _ _ ha hx hy q k).2,?_⟩
    intro k
    have h := (move _ _ _ (inverse_mem U ha) (product_mem U hx ha) (product_mem U hy ha) q k).2
    rwa [word_cancel_right U ha hx,word_cancel_right U ha hy] at h

theorem metric_cuts_congr {J : M.obj} (D : MetricCuts U F)
    (eq : ∀ x y, M.mem x U.carrier → M.mem y U.carrier →
      ∀ q : Radius M, q.small J x y ↔ q.small F x y) : MetricCuts U J := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨q,h⟩ := D.finite x y hx hy
    exact ⟨q,(eq _ _ hx hy q).mpr h⟩
  · exact fun _ _ hx hy q r le h => (eq _ _ hx hy r).mpr
      (D.upper _ _ hx hy q r le ((eq _ _ hx hy q).mp h))
  · intro x y hx hy q h
    obtain ⟨r,le,no,k⟩ := D.rounded _ _ hx hy q ((eq _ _ hx hy q).mp h)
    exact ⟨r,le,no,(eq _ _ hx hy r).mpr k⟩
  · exact fun _ hx q => (eq _ _ hx hx q).mpr (D.diag _ hx q)
  · exact fun _ _ hx hy q h => (eq _ _ hy hx q).mpr (D.symm _ _ hx hy q ((eq _ _ hx hy q).mp h))
  · exact fun _ _ _ hx hy hz q r s sum k l => (eq _ _ hx hz s).mpr (D.triangle _ _ _ hx hy hz
      q r s sum ((eq _ _ hx hy q).mp k) ((eq _ _ hy hz r).mp l))
  · exact fun _ _ _ ha hx hy q => (eq _ _ hx hy q).trans ((D.left _ _ _ ha hx hy q).trans
      (eq _ _ (product_mem U ha hx) (product_mem U ha hy) q).symm)
  · exact fun _ _ _ ha hx hy q => (eq _ _ hx hy q).trans ((D.right _ _ _ ha hx hy q).trans
      (eq _ _ (product_mem U hx ha) (product_mem U hy ha) q).symm)

/-- On the exact split alphabet, no chart or inclusion is replaced.
The same set J reads the original mixed budget and the pure budget. -/
theorem signed_graev_cut {A C D E : M.obj}
    (Base : SignedGroupChart M A) (S : SignedGroupChart M C)
    (V : SignedGroupChart M D) (T : SignedGroupChart M E)
    (cover : ∀ i, M.mem i E → M.mem i C ∨ M.mem i D)
    {p v : M.obj} (JL : LiteralInclusion Base.group S.group p)
    (JR : LiteralInclusion Base.group V.group v)
    (IL : LiteralInclusion S.group T.group f) (IR : LiteralInclusion V.group T.group g)
    (DL : MetricCuts S.group d) (DR : MetricCuts V.group e)
    (same : Agrees M Base.group.carrier d e p v) :
    ∃ B Q J, MetricCuts T.group J ∧
      (∀ x y, M.mem x S.group.carrier → M.mem y V.group.carrier → ∀ q : Radius M,
        q.small B x y ↔ Witness M Base.group.carrier d e p v x y q) ∧
      PairGraph T.group Q S.group.carrier V.group.carrier f g d e B J ∧
      PairGraph T.group Q S.group.carrier V.group.carrier f g d e M.empty J ∧
      (∀ x y, M.mem x S.group.carrier → M.mem y S.group.carrier → ∀ q : Radius M,
        q.small d x y → q.small J x y) ∧
      (∀ x y, M.mem x V.group.carrier → M.mem y V.group.carrier → ∀ q : Radius M,
        q.small e x y → q.small J x y) := by
  have square : CommonImage Base.group p v f g := by
    intro x hx
    rw [IL.read _ (JL.embed.1.1.2 _ hx).1,IR.read _ (JR.embed.1.1.2 _ hx).1,
      JL.read x hx,JR.read x hx]
  obtain ⟨B,Q,J,F,read,P,G,eq⟩ := flatten_graphs JL.embed JR.embed IL.embed IR.embed square DL DR same
  have m := G.metric_cuts IL.embed IR.embed DL DR (signed_pair_reach T S V cover G IL IR DL DR)
  refine ⟨B,Q,J,metric_cuts_congr m eq,read,P,
    ⟨G.product,fun _ _ hx hy q => (eq _ _ hx hy q).trans (G.read _ _ hx hy q)⟩,?_,?_⟩
  · intro x y hx hy q h
    simpa only [IL.read x hx,IL.read y hy] using P.left IL.embed hx hy h
  · intro x y hx hy q h
    simpa only [IR.read x hx,IR.read y hy] using P.right IR.embed hx hy h
end IU16410.DouchaMixed
