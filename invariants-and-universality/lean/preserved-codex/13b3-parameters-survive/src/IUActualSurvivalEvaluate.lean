import IUActualSurvivalBase

/-! Absolute evaluation inside a transitive arena containing the carrier,
the actual set of selected conditions, and the name. The external preorder
need not live in that arena and no genericity is used. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open IUActualGroundForcing ZFSet
universe u

set_option maxHeartbeats 1200000

def childAt (C x y : ZFSet.{u}) : Prop := ∃ p ∈ C, pair y p ∈ x

def evalRow (X g x F z : ZFSet.{u}) : Prop :=
  ∃ y ∈ X, childAt g x y ∧ pair y z ∈ F

/-- Every child is assigned, even if its condition was not selected. -/
def evalValid (X C g F : ZFSet.{u}) : Prop :=
  ∀ t ∈ F, ∃ x ∈ X, ∃ v ∈ X, t = pair x v ∧
    (∀ y ∈ X, childAt C x y → ∃ w ∈ X, pair y w ∈ F) ∧
    ∀ z ∈ X, z ∈ v ↔ evalRow X g x F z

def evalCovers (X C g x F : ZFSet.{u}) : Prop :=
  evalValid X C g F ∧ ∃ v ∈ X, pair x v ∈ F

def evalLeast (X C g x F : ZFSet.{u}) : Prop :=
  evalCovers X C g x F ∧ ∀ H ∈ X, evalCovers X C g x H → ∀ t ∈ F, t ∈ H

variable {I : Type} {c d f a b : Fn.{u} I}

theorem DP.childAt (hc : DF c) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => Survival.childAt (c W v) (a W v) (b W v)) := by
  unfold Survival.childAt
  apply DP.bex hc
  exact (hb.up.pair (DF.var (.inr 0))).mem ha.up

theorem DP.evalRow (hd : DF d) (ha : DF a) (hf : DF f) (hb : DF b) :
    DP (I := I) (fun W v => Survival.evalRow W.X (d W v) (a W v) (f W v) (b W v)) := by
  unfold Survival.evalRow
  apply DP.exM
  have y := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (DP.childAt hd.up ha.up y).and ((y.pair hb.up).mem hf.up)

theorem DP.evalValid (hc : DF c) (hd : DF d) (hf : DF f) :
    DP (I := I) (fun W v => Survival.evalValid W.X (c W v) (d W v) (f W v)) := by
  unfold Survival.evalValid
  apply DP.ball hf
  apply DP.exM
  apply DP.exM
  have t := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have x := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have v := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  refine (t.eq (x.pair v)).and (DP.and ?_ ?_)
  · apply DP.allM
    refine (DP.childAt hc.up.up.up.up x.up y).imp ?_
    apply DP.exM
    exact (y.up.pair (DF.var (.inr 0))).mem hf.up.up.up.up.up
  · apply DP.allM
    exact (y.mem v.up).iff (DP.evalRow hd.up.up.up.up x.up hf.up.up.up.up y)

theorem DP.evalCovers (hc : DF c) (hd : DF d) (ha : DF a) (hf : DF f) :
    DP (I := I) (fun W v => Survival.evalCovers W.X (c W v) (d W v) (a W v) (f W v)) := by
  unfold Survival.evalCovers
  refine (DP.evalValid hc hd hf).and ?_
  apply DP.exM
  exact (ha.up.pair (DF.var (.inr 0))).mem hf.up

theorem DP.evalLeast (hc : DF c) (hd : DF d) (ha : DF a) (hf : DF f) :
    DP (I := I) (fun W v => Survival.evalLeast W.X (c W v) (d W v) (a W v) (f W v)) := by
  unfold Survival.evalLeast
  refine (DP.evalCovers hc hd ha hf).and ?_
  apply DP.allM
  have H := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  refine (DP.evalCovers hc.up hd.up ha.up H).imp ?_
  apply DP.ball hf.up
  exact (DF.var (.inr 0)).mem H.up

variable {W : Arena.{u}} {M X F x y z : ZFSet.{u}} (P : InternalForcing M)
  (G : Set P.Conditions)

theorem childAt_rank {C : ZFSet.{u}} (h : childAt C x y) : y.rank < x.rank := by
  obtain ⟨_,_,t⟩ := h
  exact child_rank t

theorem childAt_mem {C : ZFSet.{u}} (tr : X.IsTransitive) (hx : x ∈ X) (h : childAt C x y) :
    y ∈ X := by
  obtain ⟨_,_,t⟩ := h
  exact tr.mem_trans (mem_singleton.mpr rfl) (tr.mem_trans (mem_insert _ _) (tr.mem_trans t hx))

theorem selected_child (h : childAt (filterSet P G) x y) : childAt P.carrier x y := by
  obtain ⟨p,hp,t⟩ := h
  obtain ⟨q,rfl⟩ := mem_range.mp hp
  exact ⟨_,q.val.prop,t⟩

theorem val_child_iff (x z : ZFSet.{u}) :
    z ∈ val P G x ↔ ∃ y, childAt (filterSet P G) x y ∧ z = val P G y := by
  rw [mem_val]
  constructor
  · rintro ⟨y,p,t,hp,rfl⟩
    exact ⟨y,⟨_,(mem_filterSet P G p).mpr hp,t⟩,rfl⟩
  · rintro ⟨y,⟨p,hp,t⟩,rfl⟩
    obtain ⟨q,rfl⟩ := mem_range.mp hp
    exact ⟨_,q.val,t,q.prop,rfl⟩

/-- Absolute soundness of any candidate graph in the transitive arena. -/
theorem eval_value (tr : X.IsTransitive)
    (h : evalValid X P.carrier (filterSet P G) F) (he : pair x z ∈ F) : z = val P G x := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction generalizing z with
  | h x ih =>
    obtain ⟨a,ha,b,hb,e,dom,row⟩ := h _ he
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    apply ZFSet.ext
    intro t
    rw [val_child_iff]
    constructor
    · intro ht
      obtain ⟨y,_,hy,hy'⟩ := (row t (tr.mem_trans ht hb)).mp ht
      exact ⟨y,hy,ih y (childAt_rank hy) hy'⟩
    · rintro ⟨y,hy,rfl⟩
      have k := childAt_mem tr ha hy
      obtain ⟨w,hw,hw'⟩ := dom y k (selected_child P G hy)
      rw [← ih y (childAt_rank hy) hw']
      exact (row w hw).mpr ⟨y,k,hy,hw'⟩

/-- A convenient external invariant for combining overlapping literal graphs. -/
def evalCorrect (X F : ZFSet.{u}) : Prop :=
  ∀ t ∈ F, ∃ x ∈ X, val P G x ∈ X ∧ t = pair x (val P G x) ∧
    ∀ y, childAt P.carrier x y → pair y (val P G y) ∈ F

theorem eval_correct (tr : X.IsTransitive) (h : evalValid X P.carrier (filterSet P G) F) :
    evalCorrect P G X F := by
  intro t ht
  obtain ⟨x,hx,v,hv,rfl,dom,_⟩ := h t ht
  obtain rfl := eval_value P G tr h ht
  refine ⟨x,hx,hv,rfl,fun y hy => ?_⟩
  obtain ⟨w,_,hw⟩ := dom y (childAt_mem tr hx hy) hy
  rwa [← eval_value P G tr h hw]

theorem eval_entry (h : evalCorrect P G X F) (he : pair x z ∈ F) :
    z = val P G x ∧ val P G x ∈ X ∧
      ∀ y, childAt P.carrier x y → pair y (val P G y) ∈ F := by
  obtain ⟨a,_,ha,e,dom⟩ := h _ he
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨rfl,ha,dom⟩

theorem eval_row (tr : X.IsTransitive) (hx : x ∈ X) (h : evalCorrect P G X F)
    (dom : ∀ y, childAt P.carrier x y → pair y (val P G y) ∈ F) (t : ZFSet.{u}) :
    t ∈ val P G x ↔ evalRow X (filterSet P G) x F t := by
  rw [val_child_iff]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,childAt_mem tr hx hy,hy,dom y (selected_child P G hy)⟩
  · rintro ⟨y,_,hy,h'⟩
    exact ⟨y,hy,(eval_entry P G h h').1⟩

theorem eval_valid (tr : X.IsTransitive) (h : evalCorrect P G X F) :
    evalValid X P.carrier (filterSet P G) F := by
  intro t ht
  obtain ⟨x,hx,hv,rfl,dom⟩ := h t ht
  exact ⟨x,hx,_,hv,rfl,fun y _ hy => ⟨_,(eval_entry P G h (dom y hy)).2.1,dom y hy⟩,
    fun z _ => eval_row P G tr hx h dom z⟩

theorem eval_root (tr : X.IsTransitive) (h : evalCovers X P.carrier (filterSet P G) x F) :
    pair x (val P G x) ∈ F := by
  obtain ⟨_,_,he⟩ := h.2
  rwa [← eval_value P G tr h.1 he]

variable (S : Schemes W) (hc : P.carrier ∈ W.X) (hg : filterSet P G ∈ W.X)

include S hc in
theorem children_set (hx : x ∈ W.X) :
    ∃ A ∈ W.X, ∀ y, y ∈ A ↔ childAt P.carrier x y := by
  have a := DF.var.{u} (I := Fin 2 ⊕ Fin 1)
  have pool := W.base.sUnion (W.base.sUnion hx)
  obtain ⟨A,hA,spec⟩ := S.separate (I := Fin 2)
    (fun _ w => childAt (w 0).val (w 1).val)
    (DP.childAt (a (.inl 0)) (a (.inl 1)) (a (.inr 0))) ![⟨_,hc⟩,⟨_,hx⟩] pool
  refine ⟨A,hA,fun y => ⟨fun h => ((spec y (W.tr.mem_trans h hA)).mp h).2,fun h => ?_⟩⟩
  refine (spec _ (childAt_mem W.tr hx h)).mpr ⟨?_,h⟩
  obtain ⟨_,_,h'⟩ := h
  exact child_bound h'

include S hg in
theorem eval_next (hx : x ∈ W.X) (hF : F ∈ W.X) (h : evalCorrect P G W.X F)
    (dom : ∀ y, childAt P.carrier x y → pair y (val P G y) ∈ F) :
    val P G x ∈ W.X := by
  have a := DF.var.{u} (I := Fin 3 ⊕ Fin 1)
  have pool := W.base.sUnion (W.base.sUnion hF)
  obtain ⟨Z,hZ,spec⟩ := S.separate (I := Fin 3)
    (fun U w => evalRow U.X (w 0).val (w 1).val (w 2).val)
    (DP.evalRow (a (.inl 0)) (a (.inl 1)) (a (.inl 2)) (a (.inr 0)))
    ![⟨_,hg⟩,⟨_,hx⟩,⟨_,hF⟩] pool
  suffices eq : val P G x = Z by rwa [eq]
  apply ZFSet.ext
  intro z
  rw [eval_row P G W.tr hx h dom]
  constructor
  · intro hz
    have hpool : z ∈ sUnion (sUnion F) := by
      obtain ⟨y,_,_,e⟩ := hz
      exact mem_sUnion.mpr ⟨{y,z},mem_sUnion.mpr ⟨pair y z,e,mem_pair.mpr (.inr rfl)⟩,
        mem_pair.mpr (.inr rfl)⟩
    exact (spec z (W.tr.mem_trans hpool pool)).mpr ⟨hpool,hz⟩
  · exact fun hz => ((spec z (W.tr.mem_trans hz hZ)).mp hz).2

include S hc hg in
/-- Replacement collects the least diagrams of the children. Their union
already contains the inputs for the next value, and adjoining the parent
produces the least graph for this name. -/
theorem evaluation_graph (hx : x ∈ W.X) :
    ∃ F ∈ W.X, evalLeast W.X P.carrier (filterSet P G) x F := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    obtain ⟨A,hA,children⟩ := children_set P S hc hx
    have child (y) (hy : y ∈ A) := ih y (childAt_rank ((children y).mp hy))
      (W.tr.mem_trans hy hA)
    have a := DF.var.{u} (I := Fin 2 ⊕ Fin 2)
    obtain ⟨B,hB,spec⟩ := S.replace (I := Fin 2)
      (fun U w => evalLeast U.X (w 0).val (w 1).val)
      (DP.evalLeast (a (.inl 0)) (a (.inl 1)) (a (.inr 0)) (a (.inr 1)))
      ![⟨_,hc⟩,⟨_,hg⟩] A hA (by
        intro y hy
        obtain ⟨F,hF,f⟩ := child y hy
        exact ⟨F,hF,f,fun H hH g => ZFSet.ext fun e =>
          ⟨g.2 F hF f.1 e,f.2 H hH g.1 e⟩⟩)
    have member (F) (hF : F ∈ B) :
        ∃ y ∈ A, evalLeast W.X P.carrier (filterSet P G) y F :=
      (spec F (W.tr.mem_trans hF hB)).mp hF
    have hu := W.base.sUnion hB
    have u : evalCorrect P G W.X (sUnion B) := by
      intro e he
      obtain ⟨F,hF,h⟩ := mem_sUnion.mp he
      obtain ⟨_,_,f⟩ := member F hF
      obtain ⟨y,hy,hv,eq,dom⟩ := eval_correct P G W.tr f.1.1 e h
      exact ⟨y,hy,hv,eq,fun z hz => mem_sUnion.mpr ⟨F,hF,dom z hz⟩⟩
    have dom (y) (hy : childAt P.carrier x y) : pair y (val P G y) ∈ sUnion B := by
      have h := (children y).mpr hy
      obtain ⟨F,hF,f⟩ := child y h
      exact mem_sUnion.mpr ⟨F,(spec F hF).mpr ⟨y,h,f⟩,eval_root P G W.tr f.1⟩
    have hv := eval_next P G S hg hx hu u dom
    let H := ({pair x (val P G x)} : ZFSet) ∪ sUnion B
    have root : pair x (val P G x) ∈ H := mem_union.mpr (.inl (mem_singleton.mpr rfl))
    have valid : evalCorrect P G W.X H := by
      intro e he
      rcases mem_union.mp he with he | he
      · exact ⟨x,hx,hv,mem_singleton.mp he,fun y hy => mem_union.mpr (.inr (dom y hy))⟩
      obtain ⟨z,hz,hv,eq,d⟩ := u e he
      exact ⟨z,hz,hv,eq,fun t ht => mem_union.mpr (.inr (d t ht))⟩
    refine ⟨H,W.base.union (W.base.singleton (W.base.pair hx hv)) hu,
      ⟨eval_valid P G W.tr valid,_,hv,root⟩,?_⟩
    intro K hK k e he
    have hr := eval_root P G W.tr k
    rcases mem_union.mp he with he | he
    · rwa [mem_singleton.mp he]
    obtain ⟨F,hF,hef⟩ := mem_sUnion.mp he
    obtain ⟨y,hy,f⟩ := member F hF
    have correct := eval_correct P G W.tr k.1
    have ky := (eval_entry P G correct hr).2.2 y ((children y).mp hy)
    exact f.2 K hK ⟨k.1,_,(eval_entry P G correct ky).2.1,ky⟩ e hef

include S hc hg in
/-- Internal valuation of a name from an external forcing. In fact the
claim holds for every set in the arena, including malformed names. -/
theorem evaluated_mem (hx : x ∈ W.X) : val P G x ∈ W.X := by
  obtain ⟨_,_,f⟩ := evaluation_graph P G S hc hg hx
  obtain ⟨v,hv,he⟩ := f.1.2
  rwa [← eval_value P G W.tr f.1.1 he]

end IU.CardinalFoundation.Survival
