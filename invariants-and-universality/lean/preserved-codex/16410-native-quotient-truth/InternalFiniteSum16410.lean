import InternalSortedFinite16410
import InternalOrderedPadding16410

/-! Model-coded finite sums over actual ordered subsets, with a proved
restriction/zero-padding law. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

namespace IU16410.CentralPool.FiniteAxes
open ZFCModel
open SINMetric (WordValue RawWordValue raw_word_value dRawWordValue word_value_unique)
variable {M : ZFCModel.{0}}

def OrderChart (M : ZFCModel.{0}) (r A n f : M.obj) : Prop :=
  (M.Map f A n ∧ M.InjOn f A) ∧
    (∀ i, M.mem i n → ∃ t, M.atPair f t i) ∧
    ∀ s t i j, M.atPair f s i → M.atPair f t j →
      (M.atPair r s t ↔ M.mem i j)

theorem dOrderChart (M : ZFCModel.{0}) (r A n f : Nat) :
    M.D (fun E => OrderChart M (E r) (E A) (E n) (E f)) := by
  unfold OrderChart
  apply D.both
  · apply D.injection
  · sets16410

def ChartReads (M : ZFCModel.{0}) (f F w : M.obj) : Prop :=
  ∀ t i x, M.atPair f t i → M.atPair F t x → M.atPair w i x

theorem dChartReads (M : ZFCModel.{0}) (f F w : Nat) :
    M.D (fun E => ChartReads M (E f) (E F) (E w)) := by
  unfold ChartReads
  sets16410

def RawFoldOn (M : ZFCModel.{0}) (B mul one emptyCode omega r A F z : M.obj) : Prop :=
  ∃ n f w, M.mem n omega ∧ OrderChart M r A n f ∧
    M.Map w n B ∧ ChartReads M f F w ∧ RawWordValue M B mul one emptyCode w n z

theorem dRawFoldOn (M : ZFCModel.{0}) (B mul one emptyCode omega r A F z : Nat) :
    M.D (fun E => RawFoldOn M (E B) (E mul) (E one) (E emptyCode) (E omega) (E r) (E A) (E F) (E z)) := by
  unfold RawFoldOn
  apply D.some
  apply D.some
  apply D.some
  exact (D.atom M 2 (omega+3)).both ((dOrderChart M (r+3) (A+3) 2 1).both
    ((D.graph M 0 2 (B+3)).both ((dChartReads M 1 (F+3) 0).both
      (dRawWordValue M (B+3) (mul+3) (one+3) (emptyCode+3) 0 2 (z+3)))))

def FoldOn (G : GroupCode M) (r A F z : M.obj) : Prop :=
  RawFoldOn M G.carrier G.mul G.id M.empty M.omega r A F z

theorem restrict_order {r A B : M.obj} (w : M.WellOrder B r) (ab : M.sub A B) :
    M.WellOrder A r :=
  ⟨fun _ _ hx hy => w.trich _ _ (ab _ hx) (ab _ hy),
    fun _ hx => w.irr _ (ab _ hx),
    fun T s nt => w.least T (fun x hx => ab x (s x hx)) nt⟩

private theorem word_along (G : GroupCode M) {r A n f F : M.obj}
    (h : OrderChart M r A n f) (FF : M.Map F A G.carrier) :
    ∃ w, M.Map w n G.carrier ∧ ChartReads M f F w := by
  obtain ⟨R,hR⟩ := M.relate n G.carrier (push f (M.env F))
    (fun E => ∃ t, M.atPair (E 2) t (E 0) ∧ M.atPair (E 3) t (E 1)) (by sets16410)
  change M.Rel n G.carrier R (fun i z => ∃ t, M.atPair f t i ∧ M.atPair F t z) at hR
  obtain ⟨v,vm,read⟩ := select hR (fun i hi => by
    obtain ⟨t,ti⟩ := h.2.1 i hi
    have ta := (pair_domain h.1.1 ti).1
    exact ⟨_,(FF.2 _ ta).1,t,ti,(FF.2 _ ta).2⟩)
  refine ⟨v,vm,fun t i x ti tx => ?_⟩
  have fi := (pair_domain h.1.1 ti).2
  obtain ⟨s,si,sx⟩ := read i fi
  have eq := h.1.2 _ _ (pair_domain h.1.1 si).1 (pair_domain h.1.1 ti).1
    ((map_at h.1.1 si).trans (map_at h.1.1 ti).symm)
  subst s
  have vix := (map_at FF sx).symm.trans (map_at FF tx)
  exact vix ▸ (vm.2 _ fi).2

theorem finite_fold_exists (G : GroupCode M) {r A F : M.obj}
    (fin : FiniteSet M A) (ord : M.WellOrder A r)
    (tr : ∀ x y z, M.mem x A → M.mem y A → M.mem z A →
      M.atPair r x y → M.atPair r y z → M.atPair r x z)
    (Fmap : M.Map F A G.carrier) : ∃ z, M.mem z G.carrier ∧ FoldOn G r A F z := by
  obtain ⟨n,hn,eq⟩ := fin
  obtain ⟨f,fm,inj,onto,ordered⟩ := finite_sorted hn eq ord tr
  have ch : OrderChart M r A n f := by
    refine ⟨⟨fm,inj⟩,fun i hi => ?_,fun x y i j p q => ?_⟩
    · obtain ⟨x,hx,e⟩ := onto i hi
      exact ⟨x,e ▸ (fm.2 _ hx).2⟩
    · rw [← map_at fm p,← map_at fm q]
      exact ordered x y (pair_domain fm p).1 (pair_domain fm q).1
  obtain ⟨w,wm,rw⟩ := word_along G ch Fmap
  obtain ⟨z,val,_⟩ := word_value_unique G hn wm
  obtain ⟨p,ps,pz⟩ := val
  exact ⟨z,(pair_domain ps.map pz).2,n,f,w,hn,ch,wm,rw,(raw_word_value G hn wm).mpr ⟨p,ps,pz⟩⟩

/-- Extending the true support by unit values gives exactly the same
finite sum, regardless of the choice of increasing coded roster. -/
theorem finite_fold_padding (G : GroupCode M) {r A B F H a b : M.obj}
    (ab : M.sub A B)
    (FF : M.Map F A G.carrier) (HH : M.Map H B G.carrier)
    (keep : ∀ t, M.mem t A → M.app H t = M.app F t)
    (zero : ∀ t, M.mem t B → ¬M.mem t A → M.app H t = G.id)
    (fa : FoldOn G r A F a) (fb : FoldOn G r B H b) : a = b := by
  obtain ⟨m,f,l,hm,cf,lm,cl,la⟩ := fa
  obtain ⟨n,g,w,hn,cg,wm,cw,wb⟩ := fb
  have FM := cf.1.1
  have GM := cg.1.1
  obtain ⟨R,hR⟩ := M.relate m n (push f (M.env g))
    (fun E => ∃ t, M.atPair (E 2) t (E 0) ∧ M.atPair (E 3) t (E 1)) (by sets16410)
  change M.Rel m n R (fun i j => ∃ t, M.atPair f t i ∧ M.atPair g t j) at hR
  obtain ⟨j,jm,jr⟩ := select hR (fun i hi => by
    obtain ⟨t,ti⟩ := cf.2.1 i hi
    have tb := ab _ (pair_domain FM ti).1
    exact ⟨_,(GM.2 _ tb).1,t,ti,(GM.2 _ tb).2⟩)
  have mono (i k) (hi : M.mem i m) (hk : M.mem k m) (ik : M.mem i k) :
      M.mem (M.app j i) (M.app j k) := by
    obtain ⟨t,t_i,t_j⟩ := jr i hi
    obtain ⟨u,u_k,u_j⟩ := jr k hk
    exact (cg.2.2 _ _ _ _ t_j u_j).mp ((cf.2.2 _ _ _ _ t_i u_k).mpr ik)
  have reads (i) (hi : M.mem i m) : M.app w (M.app j i) = M.app l i := by
    obtain ⟨t,ti,tj⟩ := jr i hi
    have ta := (pair_domain FM ti).1
    have tb := (pair_domain GM tj).1
    exact (map_at wm (cw _ _ _ tj (keep _ ta ▸ (HH.2 _ tb).2))).trans
      (map_at lm (cl _ _ _ ti (FF.2 _ ta).2)).symm
  have miss (i) (hi : M.mem i n) (no : ¬∃ k, M.atPair j k i) : M.app w i = G.id := by
    obtain ⟨t,ti⟩ := cg.2.1 i hi
    have tb := (pair_domain GM ti).1
    have ta : ¬M.mem t A := by
      intro ha
      have fi := (FM.2 _ ha).2
      obtain ⟨s,si,sj⟩ := jr _ (FM.2 _ ha).1
      have eq := cf.1.2 _ _ (pair_domain FM si).1 ha (map_at FM si)
      subst s
      have e := (map_at GM sj).symm.trans (map_at GM ti)
      exact no ⟨_,e ▸ (jm.2 _ (pair_domain FM fi).2).2⟩
    exact map_at wm (cw _ _ _ ti (zero t tb ta ▸ (HH.2 _ tb).2))
  exact ordered_padding_product G hm hn jm lm wm mono reads miss
    ((raw_word_value G hm lm).mp la) ((raw_word_value G hn wm).mp wb)

theorem finite_fold_unique (G : GroupCode M) {r A F a b : M.obj}
    (f : M.Map F A G.carrier) (pa : FoldOn G r A F a) (pb : FoldOn G r A F b) : a = b :=
  finite_fold_padding G (fun _ h => h) f f (fun _ _ => rfl) (fun _ h no => (no h).elim) pa pb


/-- The true coded finite sum is additive on one common operand roster.
This applies equally to internal nonstandard finite rosters. -/
theorem finite_fold_product (G : GroupCode M) (abel : Heisenberg.Abelian G)
    {r A F H T a b c : M.obj}
    (FF : M.Map F A G.carrier) (HH : M.Map H A G.carrier) (TT : M.Map T A G.carrier)
    (sum : ∀ x, M.mem x A → M.app T x = G.prod (M.app F x) (M.app H x))
    (fa : FoldOn G r A F a) (fb : FoldOn G r A H b) (fc : FoldOn G r A T c) :
    G.prod a b = c := by
  obtain ⟨n,f,l,hn,chart,lm,lr,la⟩ := fa
  obtain ⟨v,vm,vr⟩ := word_along G chart HH
  obtain ⟨w,wm,wr⟩ := word_along G chart TT
  obtain ⟨bb,bw,_⟩ := word_value_unique G hn vm
  obtain ⟨cc,cw,_⟩ := word_value_unique G hn wm
  have bee : bb = b := finite_fold_unique G HH
    ⟨n,f,v,hn,chart,vm,vr,(raw_word_value G hn vm).mpr bw⟩ fb
  have cee : cc = c := finite_fold_unique G TT
    ⟨n,f,w,hn,chart,wm,wr,(raw_word_value G hn wm).mpr cw⟩ fc
  have pt (i) (hi : M.mem i n) : M.app w i = G.prod (M.app l i) (M.app v i) := by
    obtain ⟨x,xi⟩ := chart.2.1 i hi
    have xx := (pair_domain chart.1.1 xi).1
    rw [map_at wm (wr _ _ _ xi (TT.2 _ xx).2),map_at lm (lr _ _ _ xi (FF.2 _ xx).2),
      map_at vm (vr _ _ _ xi (HH.2 _ xx).2),sum _ xx]
  exact bee ▸ cee ▸ common_roster_product G abel hn lm vm wm pt
    ((raw_word_value G hn lm).mp la) bw cw

end IU16410.CentralPool.FiniteAxes

#print axioms IU16410.CentralPool.FiniteAxes.dRawFoldOn
#print axioms IU16410.CentralPool.FiniteAxes.finite_fold_exists
#print axioms IU16410.CentralPool.FiniteAxes.finite_fold_padding
#print axioms IU16410.CentralPool.FiniteAxes.finite_fold_unique
#print axioms IU16410.CentralPool.FiniteAxes.finite_fold_product
