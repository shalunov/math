import GreedyBase16410
/-! Comparison of internally wellordered prefixes. The minimal disagreement
sets are separated in the constructible class itself. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s D x y z : Obj M}

def Functional (M : ZFCModel.{0}) (T : Obj M) :=
  ∀ i x y z w, Derive M T i x y z → Derive M T i x y w → z=w

theorem unique_choice (o : M.Ordinal I.val) (f : Functional M T)
    (w : IWO M A r) (h : Greedy M U I T A r x) (k : Greedy M U I T A r y) : x=y := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := k
  rcases b with ⟨m,e⟩|⟨l,i,p,q,h,g⟩ <;> rcases d with ⟨n,t⟩|⟨s,j,z,w',k,r'⟩
  · exact (o.2.2 _ _ m n).elim Subtype.ext
      (fun d => d.elim (fun i => (t x m u a i).elim) (fun i => (e y n v c i).elim))
  · exact (s ⟨x,m,u,a⟩).elim
  · exact (l ⟨y,n,v,c⟩).elim
  have one := g j z w' y k
  have two := r' i p q x h
  rcases o.2.2 _ _ h.1 k.1 with b|b|b
  · have eq : i=j := Subtype.ext b
    subst j
    rcases w.2.2.1 p z h.2.1 k.2.1 with rfl|d|d
    · rcases w.2.2.1 q w' h.2.2.1 k.2.2.1 with rfl|e|e
      · exact f _ _ _ _ _ h.2.2.2.2.2 k.2.2.2.2.2
      · exact (two (.inr ⟨rfl,.inr ⟨rfl,e⟩⟩)).elim
      exact (one (.inr ⟨rfl,.inr ⟨rfl,e⟩⟩)).elim
    · exact (two (.inr ⟨rfl,.inl d⟩)).elim
    exact (one (.inr ⟨rfl,.inl d⟩)).elim
  · exact (two (.inl b)).elim
  exact (one (.inl b)).elim

theorem greedy_congr (h : Greedy M U I T A r z)
    (e : ∀ x y, mem M x A → mem M y A → (hit M r x y ↔ hit M s x y)) :
    Greedy M U I T A s z := by
  refine ⟨h.1,h.2.1,Or.imp_right ?_ h.2.2⟩
  rintro ⟨w,i,x,y,t,k⟩
  refine ⟨w,i,x,y,t,fun j u v a l q => k j u v a l ?_⟩
  unfold Earlier at q
  rwa [←e u x l.2.1 t.2.1,←e v y l.2.2.1 t.2.2.1] at q

def Pred (M : ZFCModel.{0}) (A r x y : Obj M) := mem M y A ∧ hit M r y x

def RunOK (M : ZFCModel.{0}) (U I T A r : Obj M) :=
  IWO M A r ∧ ∀ x, mem M x A → ∃ D,
    (∀ y, mem M y D ↔ Pred M A r x y) ∧ Greedy M U I T D r x

theorem RunOK.inside (h : RunOK M U I T A r) (hx : mem M x A) : mem M x U :=
  (h.2 _ hx).choose_spec.2.1

def Same (M : ZFCModel.{0}) (A r B s x : Obj M) :=
  mem M x A ∧ mem M x B ∧ (∀ y, Pred M A r x y ↔ Pred M B s x y) ∧
    ∀ y, Pred M A r x y → ∀ z, Pred M A r y z ↔ Pred M B s y z

theorem Same.symm (e : Same M A r B s x) : Same M B s A r x :=
  ⟨e.2.1,e.1,fun _ => (e.2.2.1 _).symm,fun _ m _ =>
    (e.2.2.2 _ ((e.2.2.1 _).mpr m) _).symm⟩

theorem Same.lower (e : Same M A r B s x) (w : IWO M A r)
    (h : Pred M A r x y) : Same M A r B s y :=
  ⟨h.1,((e.2.2.1 _).mp h).1,e.2.2.2 _ h,fun _ m =>
    e.2.2.2 _ ⟨m.1,w.2.1 _ _ _ m.1 h.1 e.1 m.2 h.2⟩⟩

def BreakAt (M : ZFCModel.{0}) (A r B s x : Obj M) :=
  mem M x A ∧ ¬ Same M A r B s x ∧ ∀ y, Pred M A r x y → Same M A r B s y
theorem first_break (w : IWO M A r) (n : ¬∀ x, mem M x A → Same M A r B s x) :
    ∃ x, BreakAt M A r B s x := by
  have d : Test M (fun e => ¬Same M (e 1) (e 2) (e 3) (e 4) (e 0)) := by
    unfold Same Pred
    inner16410
  obtain ⟨p,t⟩ := d
  obtain ⟨S,u⟩ := obj_separation p (push A (push r (push B (fun _ => s)))) A
  have e (x) : mem M x S ↔ mem M x A ∧ ¬Same M A r B s x :=
    (u x).trans (and_congr Iff.rfl (t _))
  push Not at n
  obtain ⟨x,m,g⟩ := n
  obtain ⟨y,a,b⟩ := w.2.2.2 S (fun _ l => ((e _).mp l).1) ⟨x,(e x).mpr ⟨m,g⟩⟩
  exact ⟨y,((e _).mp a).1,((e _).mp a).2,fun z v => Classical.byContradiction
    fun bad => b z ((e _).mpr ⟨v.1,bad⟩) v.2⟩

theorem BreakAt.lower (u : BreakAt M A r B s x) (v : BreakAt M B s A r y)
    (w : IWO M B s) (h : Pred M A r x z) : Pred M B s y z := by
  have e := (u.2.2 _ h).symm
  rcases w.2.2.1 z y e.1 v.1 with rfl|m|m
  · exact (v.2.1 e).elim
  · exact ⟨e.1,m⟩
  exact (v.2.1 (e.lower w ⟨v.1,m⟩)).elim

theorem compare_run (o : M.Ordinal I.val) (f : Functional M T)
    (h : RunOK M U I T A r) (k : RunOK M U I T B s) :
    (∀ x, mem M x A → Same M A r B s x) ∨ ∀ x, mem M x B → Same M B s A r x := by
  apply or_iff_not_imp_left.mpr
  intro g
  by_contra d
  obtain ⟨x,u⟩ := first_break h.1 g
  obtain ⟨y,v⟩ := first_break k.1 d
  have eq (z) : Pred M A r x z ↔ Pred M B s y z :=
    ⟨u.lower v k.1,v.lower u h.1⟩
  obtain ⟨C,a,m⟩ := h.2 _ u.1
  obtain ⟨D,b,n⟩ := k.2 _ v.1
  have e : C=D := obj_ext _ _ fun z => (a z).trans ((eq z).trans (b z).symm)
  subst D
  have rel (p q) (hp : mem M p C) (hq : mem M q C) : hit M s p q ↔ hit M r p q := by
    have l := (u.2.2 q ((a q).mp hq)).2.2.1 p
    exact ⟨fun z => (l.mpr ⟨((b p).mp hp).1,z⟩).2,fun z => (l.mp ⟨((a p).mp hp).1,z⟩).2⟩
  have e := unique_choice o f (h.1.restrict fun _ i => ((a _).mp i).1) m (greedy_congr n rel)
  subst y
  exact u.2.1 ⟨u.1,v.1,eq,fun z t => (u.2.2 z t).2.2.1⟩

end IU16410.Construct.GreedyOrder
