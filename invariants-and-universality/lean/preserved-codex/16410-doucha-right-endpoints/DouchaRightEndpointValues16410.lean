import DouchaRightNodeTransfer16410

/-! A hereditary value-map update for one right transfer. The original
model-coded node, path, and interval tables do not change. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

private def RawPatchedValue (M : ZFCModel.{0}) (lo hi val mul cut a inv t z : M.obj) : Prop :=
  ∃ l h v, M.atPair lo t l ∧ M.atPair hi t h ∧ M.atPair val t v ∧
    ((h = cut ∧ l ≠ cut ∧ MulValues M mul v inv z) ∨
     (l = cut ∧ h ≠ cut ∧ MulValues M mul a v z) ∨
     (l ≠ cut ∧ h ≠ cut ∧ z = v))

private theorem dRawPatchedValue (M : ZFCModel.{0}) (lo hi val mul cut a inv t z : Nat) :
    M.D (fun s => RawPatchedValue M (s lo) (s hi) (s val) (s mul) (s cut)
      (s a) (s inv) (s t) (s z)) := by
  unfold RawPatchedValue
  repeat first | apply dMulValues | apply D.atPair | apply D.equal |
    apply D.some | apply D.both | apply D.either | apply D.neg

private def PatchedValue (M : ZFCModel.{0}) (G : GroupCode M)
    (l h v cut a z : M.obj) : Prop :=
  (h = cut ∧ l ≠ cut ∧ z = G.prod v (G.inverse a)) ∨
  (l = cut ∧ h ≠ cut ∧ z = G.prod a v) ∨
  (l ≠ cut ∧ h ≠ cut ∧ z = v)

private theorem raw_patched_value_iff (G : GroupCode M)
    {lo hi val N top cut a t z : M.obj}
    (L : M.Map lo N top) (H : M.Map hi N top) (V : M.Map val N G.carrier)
    (aG : M.mem a G.carrier) (tn : M.mem t N) :
    RawPatchedValue M lo hi val G.mul cut a (G.inverse a) t z ↔
      PatchedValue M G (M.app lo t) (M.app hi t) (M.app val t) cut a z := by
  have vG := (V.2 _ tn).1
  have hi := inverse_mem G aG
  constructor
  · rintro ⟨l,h,v,rL,rH,rV,cases⟩
    rw [map_at L rL,map_at H rH,map_at V rV]
    have vv : M.mem v G.carrier := (pair_domain V rV).2
    exact cases.elim (fun q => .inl ⟨q.1,q.2.1,((mul_values_iff G vv hi).mp q.2.2).symm⟩)
      (fun q => q.elim (fun r => .inr (.inl ⟨r.1,r.2.1,((mul_values_iff G aG vv).mp r.2.2).symm⟩))
        (fun r => .inr (.inr r)))
  · intro cases
    refine ⟨_,_,_,(L.2 _ tn).2,(H.2 _ tn).2,(V.2 _ tn).2,?_⟩
    exact cases.elim (fun q => .inl ⟨q.1,q.2.1,(mul_values_iff G vG hi).mpr q.2.2.symm⟩)
      (fun q => q.elim (fun r => .inr (.inl ⟨r.1,r.2.1,(mul_values_iff G aG vG).mpr r.2.2.symm⟩))
        (fun r => .inr (.inr r)))

private theorem patched_value_unique (G : GroupCode M)
    {l h v cut a x y : M.obj} (X : PatchedValue M G l h v cut a x)
    (Y : PatchedValue M G l h v cut a y) : x = y := by
  rcases X with ⟨hc,lc,xe⟩|⟨lc,hc,xe⟩|⟨lc,hc,xe⟩ <;>
    rcases Y with ⟨hc',lc',ye⟩|⟨lc',hc',ye⟩|⟨lc',hc',ye⟩
  · exact xe.trans ye.symm
  · exact (lc lc').elim
  · exact (hc' hc).elim
  · exact (lc' lc).elim
  · exact xe.trans ye.symm
  · exact (lc' lc).elim
  · exact (hc hc').elim
  · exact (lc lc').elim
  · exact xe.trans ye.symm

private theorem literal_mul {G U : GroupCode M} {f x y : M.obj}
    (emb : Embedding G U f) (lit : ∀ x, M.mem x G.carrier → M.app f x = x)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    G.prod x y = U.prod x y := by
  simpa only [lit _ (product_mem G hx hy), lit _ hx, lit _ hy] using emb.1.2.2 x y hx hy

private theorem literal_inv {G U : GroupCode M} {f a : M.obj}
    (emb : Embedding G U f) (lit : ∀ x, M.mem x G.carrier → M.app f x = x)
    (h : M.mem a G.carrier) : G.inverse a = U.inverse a := by
  have ih := inverse_mem G h
  have ai := lit _ ih ▸ (emb.1.1.2 _ ih).1
  have au := lit _ h ▸ (emb.1.1.2 _ h).1
  have id := (lit _ G.unit_mem).symm.trans emb.1.2.1
  have b : U.prod a (G.inverse a) = U.id :=
    (literal_mul emb lit h ih).symm.trans ((G.inv_law _ h).2.trans id)
  have eq := right_transfer_cancel U au U.unit_mem ai
  have l : U.prod U.id (U.inverse a) = U.inverse a := (U.unit_law _ (inverse_mem U au)).1
  have r : U.prod (U.inverse a) U.id = U.inverse a := (U.unit_law _ (inverse_mem U au)).2
  have e : U.prod U.id (G.inverse a) = G.inverse a := (U.unit_law _ ai).1
  rw [l,b,r,e] at eq
  exact eq.symm

/-- All three genuine endpoint classes on the old node map. -/
structure NodeValueReadback (M : ZFCModel.{0}) (G : GroupCode M)
    (N lo hi old cut a new : M.obj) : Prop where
  right : ∀ t, M.mem t N → M.app hi t = cut → M.app new t = G.prod (M.app old t) (G.inverse a)
  left : ∀ t, M.mem t N → M.app lo t = cut → M.app new t = G.prod a (M.app old t)
  unchanged : ∀ t, M.mem t N → M.app lo t ≠ cut → M.app hi t ≠ cut → M.app new t = M.app old t

/-- Rebuild just the model-set value map. Both endpoints cannot equal
the interior transfer cut: a nonroot is nonempty and the root ends at n. -/
theorem right_transfer_value_map (G : GroupCode M) {U : GroupCode M}
    {n w p i a w' p' N space parent depth paths lo hi old f : M.obj}
    (emb : Embedding G U f) (lit : ∀ x, M.mem x G.carrier → M.app f x = x)
    (aG : M.mem a G.carrier) (jN : M.mem (M.succ i) n)
    (T : InternalEvalTreeCode M U G.carrier n p N space parent depth paths lo hi old)
    (P : WordScan U w n p)
    (patch : RightWordPatch M U n i a w p w' p') :
    ∃ new, InternalEvalTreeCode M U G.carrier n p' N space parent depth paths lo hi new ∧
      NodeValueReadback M G N lo hi old (M.succ i) a new := by
  classical
  let j := M.succ i
  have exclusive (t : M.obj) (tn : M.mem t N) (lc : M.app lo t = j) (hc : M.app hi t = j) : False := by
    by_cases z : t = M.empty
    · exact not_self M n (((z ▸ hc).symm.trans T.rootHi) ▸ jN)
    · have jself : M.mem j j := by simpa only [lc,hc] using T.nonempty_nonroot t tn z
      exact not_self M j jself
  obtain ⟨new,R⟩ := M.relate N G.carrier
    (push lo (push hi (push old (push G.mul (push j (push a (M.env (G.inverse a))))))))
    (fun s => RawPatchedValue M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (dRawPatchedValue M 5 6 7 8 9 10 11 0 1)
  change M.Rel N G.carrier new (fun t z => RawPatchedValue M lo hi old G.mul j a (G.inverse a) t z) at R
  have spec (t : M.obj) (tn : M.mem t N) (z : M.obj) :=
    raw_patched_value_iff G (z:=z) (cut:=j) T.loMap T.hiMap T.valueMap aG tn
  obtain ⟨V,cases⟩ := R.map (fun t tn => by
    have vG := (T.valueMap.2 _ tn).1
    have good : ∃ v, M.mem v G.carrier ∧ PatchedValue M G (M.app lo t) (M.app hi t) (M.app old t) j a v := by
      by_cases hc : M.app hi t = j
      · exact ⟨_,product_mem G vG (inverse_mem G aG),.inl ⟨hc,fun lc => exclusive t tn lc hc,rfl⟩⟩
      · by_cases lc : M.app lo t = j
        · exact ⟨_,product_mem G aG vG,.inr (.inl ⟨lc,hc,rfl⟩)⟩
        · exact ⟨_,vG,.inr (.inr ⟨lc,hc,rfl⟩)⟩
    obtain ⟨v,vG,hit⟩ := good
    exact ⟨v,vG,(spec _ tn _).mpr hit,fun z _ h => patched_value_unique G ((spec _ tn _).mp h) hit⟩)
  have flags (t : M.obj) (tn : M.mem t N) := (spec t tn _).mp (cases t tn)
  have reads : NodeValueReadback M G N lo hi old j a new := by
    refine ⟨?_,?_,?_⟩
    · intro t tn hc
      rcases flags t tn with r|l|old
      · exact r.2.2
      · exact (l.2.1 hc).elim
      · exact (old.2.1 hc).elim
    · intro t tn lc
      rcases flags t tn with r|l|old
      · exact (r.2.1 lc).elim
      · exact l.2.2
      · exact (old.1 lc).elim
    · intro t tn lc hc
      rcases flags t tn with r|l|old
      · exact (hc r.1).elim
      · exact (lc l.1).elim
      · exact old.2.2
  refine ⟨new,⟨T.parentCode,T.loMap,T.hiMap,V,T.rootLo,T.rootHi,T.nonempty_nonroot,?_⟩,reads⟩
  intro t tn
  have vG := (T.valueMap.2 _ tn).1
  have vU := lit _ vG ▸ (emb.1.1.2 _ vG).1
  have aU := lit _ aG ▸ (emb.1.1.2 _ aG).1
  have aInv := literal_inv emb lit aG
  have lTop := (T.loMap.2 _ tn).1
  have hTop := (T.hiMap.2 _ tn).1
  have lU := (P.map.2 _ lTop).1
  have eq := T.product t tn
  rcases flags t tn with ⟨hc,lc,read⟩|⟨lc,hc,read⟩|⟨lc,hc,read⟩
  · rw [patch.otherCut _ lTop lc,hc,patch.cutHere,read,
      literal_mul emb lit vG (inverse_mem G aG),aInv]
    calc
      _ = U.prod (U.prod (M.app p (M.app lo t)) (M.app old t)) (U.inverse a) :=
        (U.assoc _ _ _ lU vU (inverse_mem U aU)).symm
      _ = _ := congrArg (fun x => U.prod x (U.inverse a)) (eq.trans (congrArg (M.app p) hc))
  · rw [lc,patch.cutHere,patch.otherCut _ hTop hc,read,literal_mul emb lit aG vG]
    have lU' := (P.map.2 _ (lc ▸ lTop)).1
    exact (right_transfer_cancel U aU lU' vU).trans
      ((congrArg (fun x => U.prod (M.app p x) (M.app old t)) lc.symm).trans eq)
  · rw [patch.otherCut _ lTop lc,patch.otherCut _ hTop hc,read]
    exact eq

/-- The new value for the selected node really is the base identity.
Every other node is governed by the same three literal endpoint cases. -/
theorem right_transfer_tree_value_readback (G : GroupCode M) {U : GroupCode M}
    {n w p i w' p' N space parent depth paths lo hi old f t : M.obj}
    (emb : Embedding G U f) (lit : ∀ x, M.mem x G.carrier → M.app f x = x)
    (jN : M.mem (M.succ i) n)
    (T : InternalEvalTreeCode M U G.carrier n p N space parent depth paths lo hi old)
    (P : WordScan U w n p) (tn : M.mem t N) (ht : M.app hi t = M.succ i)
    (patch : RightWordPatch M U n i (M.app old t) w p w' p') :
    ∃ new, InternalEvalTreeCode M U G.carrier n p' N space parent depth paths lo hi new ∧
      NodeValueReadback M G N lo hi old (M.succ i) (M.app old t) new ∧ M.app new t = G.id := by
  have aG := (T.valueMap.2 _ tn).1
  obtain ⟨new,NT,R⟩ := right_transfer_value_map G emb lit aG jN T P patch
  exact ⟨new,NT,R,(R.right t tn ht).trans (G.inv_law _ aG).2⟩

end IU16410.DouchaMixed

