import IU611ODOperations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

theorem constOD (h : OD M u v x) (hx : M.mem x a) :
    ∃ f, M.Map f M.omega a ∧ OD M u v f := by
  obtain ⟨f,m,k⟩ := makeGraph (P := fun _ y => y = x) (a := M.omega) (b := a)
    (by apply D.binary;repeat' foStep) (fun _ _ => ⟨_,hx,rfl⟩)
    (fun _ _ _ _ _ _ h k => h.trans k.symm)
  let R := fun x f => GraphOn M f M.omega ∧ ∀ i, M.mem i M.omega → M.atPair f i x
  have d : PureTwo M R := by
    intro α E X F p q
    unfold R;repeat' first | apply Pure.graph | pureStep
  refine ⟨_,m,odFrom h d (fun g => ?_)⟩
  constructor
  · rintro ⟨l,w⟩
    apply graphExt l (graph m)
    intro i hi
    exact (val l (w _ hi)).2.symm.trans (k _ hi).symm
  rintro rfl
  exact ⟨graph m,fun i hi => (k i hi) ▸ (m.2 _ hi).2⟩

def Updated (M : Sets.{u}) (f i x t : M.obj) :=
  GraphOn M t M.omega ∧ ∀ j, M.mem j M.omega →
    ((j = i → M.atPair t j x) ∧ (j ≠ i → ∀ y, M.atPair f j y → M.atPair t j y))

theorem updateOD (hf : M.Map f M.omega a) (fx : OD M u v f) (hx : M.mem x a)
    (ox : OD M u v x) (hi : M.mem i M.omega) :
    ∃ t, M.Map t M.omega a ∧ OD M u v t ∧ M.app t i = x ∧
      ∀ j, M.mem j i → M.app t j = M.app f j := by
  obtain ⟨t,m,k⟩ := updateStack hf hx i
  refine ⟨t,m,?_,(k _ hi).1 rfl,fun _ h =>
    (k _ (omegaTrans M _ hi _ h)).2 (fun e => irreflexive _ (e ▸ h))⟩
  apply odFromThree fx (ordinalOD _ _ (natOrdinal hi)) ox (P:=Updated M)
  · intro α E A B C T ha hb hc ht
    unfold Updated Ne; repeat' first | apply Pure.graph | pureStep
  intro g
  constructor
  · rintro ⟨p,l⟩
    apply graphExt p (graph m)
    intro j hj
    by_cases e : j = i
    · exact (val p ((l _ hj).1 e)).2.symm.trans ((k _ hj).1 e).symm
    exact (val p ((l _ hj).2 e _ (hf.2 _ hj).2)).2.symm.trans ((k _ hj).2 e).symm
  rintro rfl
  refine ⟨graph m,fun j hj => ⟨fun e => ?_,fun e y h => ?_⟩⟩
  · rw [←(k _ hj).1 e];exact (m.2 _ hj).2
  rw [(val (graph hf) h).2,←(k _ hj).2 e];exact (m.2 _ hj).2

theorem finiteStack (m : M.Map s M.omega a) (h : ∀ x, M.mem x a → OD M u v x)
    (hn : M.mem n M.omega) :
    ∃ t, M.Map t M.omega a ∧ OD M u v t ∧ L.Agree M n s t := by
  let P := fun n => ∃ t, M.Map t M.omega a ∧ OD M u v t ∧ L.Agree M n s t
  have d : DefPred M P := by
    apply D.unary;unfold P OD
    repeat' first | apply L.D.agree | apply D.relativeOD | foStep
  apply induct d _ _ _ hn
  · have hx := (m.2 _ z.infinity.1.1).1
    obtain ⟨_,p,w⟩ := constOD (h _ hx) hx
    exact ⟨_,p,w,fun _ _ _ e => (z.empty_spec _ e).elim⟩
  rintro i hi ⟨f,g,k,l⟩
  have hx := (m.2 _ hi).1
  obtain ⟨_,p,w,e,b⟩ := updateOD g k hx (h _ hx) hi
  refine ⟨_,p,w,?_⟩
  intro j x y hj q r
  rw [(val (graph m) q).2,(val (graph p) r).2]
  rcases succMem.mp hj with u|rfl
  · rw [b _ u]
    have v := omegaTrans M _ hi _ u
    exact l _ _ _ u (m.2 _ v).2 (g.2 _ v).2
  exact e.symm

def SliceRelation (M : Sets.{u}) (a p s w : M.obj) :=
  ∃ b v, Stacks M a b ∧ Derives M a b p v ∧ Slice M a b s v w

theorem definedOD (oa : OD M u v a) (h : ∀ x, M.mem x a → OD M u v x)
    (k : Defined M a w) : OD M u v w := by
  rcases k with rfl|⟨b,p,y,s,hb,d,hs,q⟩
  · exact ordinalOD _ _ (emptyOrdinal M)
  obtain ⟨n,hn,su⟩ := d.support hb
  obtain ⟨t,m,ot,e⟩ := finiteStack ((hb _).mp hs) h hn
  have l := q.switch hb hs ((hb _).mpr m) hn su e
  apply odFromThree oa (expressOD _ _ d.express) ot (P:=SliceRelation M)
  · intro α E A B C T ha hh hc ht
    unfold SliceRelation Slice
    repeat' first | apply Pure.stacks | apply Pure.derives | apply Pure.pushes | pureStep
  intro x
  constructor
  · rintro ⟨_,_,h',k',w'⟩
    obtain rfl := z.ext _ _ (fun i => (h' i).trans (hb i).symm)
    obtain rfl := k'.unique d
    exact z.ext _ _ (fun i => (w' i).trans (l i).symm)
  exact fun g => g.symm ▸ (show SliceRelation M a p t w from ⟨_,_,hb,d,l⟩)

end IU611.Hjorth
