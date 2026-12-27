import Levels16410

/-! Internal recursion on membership restricted to a set. A partial solution
is a set graph closed downwards relative to that set. Foundation is used
only on separated subsets, including the disagreement set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
namespace IU16410.Construct.Condense
open ZFCModel Stage
variable {M : ZFCModel.{0}} {H D R F G A B S T x y t : M.obj}

def Rule (M : ZFCModel.{0}) (H F x z : M.obj) : Prop :=
  ∀ w, M.mem w z ↔ ∃ y, M.mem y H ∧ M.mem y x ∧ M.ev F y = w

def Partial (M : ZFCModel.{0}) (H D F : M.obj) : Prop :=
  M.sub D H ∧ (∃ B, M.Map F D B) ∧
  ∀ x, M.mem x D → (∀ y, M.mem y H → M.mem y x → M.mem y D) ∧ Rule M H F x (M.ev F x)

def Value (M : ZFCModel.{0}) (H x z : M.obj) : Prop :=
  ∃ D F, Partial M H D F ∧ M.mem x D ∧ M.ev F x = z

theorem value_def {X : Type} {C : M.Ctx X} {a b : X → M.obj}
    (h : DF C a) (g : DF C b) : DP C (fun s => Value M H (a s) (b s)) := by
  unfold Value Partial Rule
  have v := h.up.up
  have w := g.up.up
  stage16410

theorem agree_run (p : Partial M H D F) (q : Partial M H A G)
    (hx : M.mem x D) (hy : M.mem x A) : M.ev F x = M.ev G x := by
  by_contra no
  obtain ⟨B,b⟩ := M.defineSet D (fun i => M.mem i A ∧ ¬ M.ev F i = M.ev G i) (by stage16410)
  obtain ⟨i,m,l⟩ := M.laws.foundation B (nonempty_set ((b x).mpr ⟨hx,hy,no⟩))
  obtain ⟨r,s,n⟩ := (b _).mp m
  apply n
  refine M.laws.ext _ _ fun z => ((p.2.2 _ r).2 z).trans (Iff.trans ?_ ((q.2.2 _ s).2 z).symm)
  refine exists_congr fun j => and_congr_right fun jh => and_congr_right fun ji => ?_
  have e : M.ev F j = M.ev G j := Classical.byContradiction fun ne =>
    l j ji ((b _).mpr ⟨(p.2.2 _ r).1 _ jh ji,(q.2.2 _ s).1 _ jh ji,ne⟩)
  rw [e]

theorem single_value {z} (a : Value M H x y) (b : Value M H x z) : y = z := by
  obtain ⟨_,_,p,h,rfl⟩ := a
  obtain ⟨_,_,q,k,rfl⟩ := b
  exact agree_run p q h k

theorem maximal_graph (M : ZFCModel.{0}) (H : M.obj) :
    ∃ D F R, Partial M H D F ∧ M.Map F D R ∧ M.Onto F D R ∧
      ∀ x, M.mem x D ↔ M.mem x H ∧ ∃ y, Value M H x y := by
  obtain ⟨D,d⟩ := M.defineSet H (fun x => ∃ y, Value M H x y)
    (DP.some (value_def DF.input1 (DF.here _)))
  have defn : DP (bindC (bindC (singleC M))) (fun s => Value M H s.1.2 s.2) :=
    value_def DF.here1 (DF.here _)
  obtain ⟨R,r⟩ := Construct.replace (A := D) (Value M H) defn (by
    intro x hx
    obtain ⟨y,w⟩ := ((d x).mp hx).2
    exact ⟨y,w,fun _ v => single_value v w⟩)
  obtain ⟨b,rel⟩ := M.defineRel D R (Value M H) defn
  obtain ⟨F,map,u⟩ := select rel (by
    intro x hx
    obtain ⟨y,w⟩ := ((d x).mp hx).2
    exact ⟨y,(r y).mpr ⟨x,hx,w⟩,w⟩)
  have v (x) (hx : M.mem x D) : Value M H x (M.ev F x) := by
    rw [ev_map map hx]; exact u _ hx
  have onto : M.Onto F D R := by
    intro z hz
    obtain ⟨x,hx,w⟩ := (r z).mp hz
    exact ⟨x,hx,single_value (u x hx) w⟩
  refine ⟨D,F,R,⟨fun _ h => ((d _).mp h).1,⟨R,map⟩,?_⟩,map,onto,d⟩
  intro x hx
  obtain ⟨A,G,p,a,e⟩ := v x hx
  have down (j) (hj : M.mem j H) (ji : M.mem j x) : M.mem j D :=
    (d j).mpr ⟨hj,_,A,G,p,(p.2.2 x a).1 j hj ji,rfl⟩
  refine ⟨down,?_⟩
  rw [← e]
  intro z
  refine ((p.2.2 _ a).2 z).trans (exists_congr fun j =>
    and_congr_right fun hj => and_congr_right fun ji => ?_)
  have eq : M.ev G j = M.ev F j :=
    single_value ⟨A,G,p,(p.2.2 x a).1 j hj ji,rfl⟩ (v _ (down j hj ji))
  rw [eq]

theorem enlarge (p : Partial M H D F) (map : M.Map F D R)
    (hx : M.mem x H) (outside : ¬ M.mem x D)
    (preds : ∀ y, M.mem y H → M.mem y x → M.mem y D) : ∃ z, Value M H x z := by
  obtain ⟨z,q⟩ := M.defineSet R (fun w => ∃ y, M.mem y H ∧ M.mem y x ∧ M.ev F y = w)
    (by stage16410)
  have step : Rule M H F x z := fun w => (q w).trans
    ⟨And.right,fun h => ⟨by obtain ⟨y,a,b,rfl⟩ := h; exact ev_mem map (preds y a b),h⟩⟩
  let A := M.adjoin D x
  let B := M.adjoin R z
  obtain ⟨r,rel⟩ := M.defineRel A B (fun i j =>
    (M.mem i D ∧ M.ev F i = j) ∨ (i = x ∧ j = z)) (by stage16410)
  obtain ⟨G,g,u⟩ := select rel (by
    intro i hi
    rcases (M.adjoin_iff _ _ _).mp hi with h|rfl
    · exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inl (ev_mem map h)),.inl ⟨h,rfl⟩⟩
    exact ⟨z,(M.adjoin_iff _ _ _).mpr (.inr rfl),.inr ⟨rfl,rfl⟩⟩)
  have inc : M.sub D A := fun _ m => (M.adjoin_iff _ _ _).mpr (.inl m)
  have here : M.mem x A := (M.adjoin_iff _ _ _).mpr (.inr rfl)
  have old (i) (hi : M.mem i D) : M.ev G i = M.ev F i := by
    rw [ev_map g (inc _ hi)]
    rcases u _ (inc _ hi) with h|⟨rfl,_⟩
    · exact h.2.symm
    exact (outside hi).elim
  have fresh : M.ev G x = z := (ev_map g here).trans
    ((u _ here).resolve_left fun w => outside w.1).2
  refine ⟨z,A,G,⟨?_,⟨B,g⟩,?_⟩,here,fresh⟩
  · intro i hi
    exact ((M.adjoin_iff _ _ _).mp hi).elim (p.1 i) (fun e => e.symm ▸ hx)
  intro i hi
  have prior : (∀ y, M.mem y H → M.mem y i → M.mem y D) ∧ Rule M H F i (M.ev G i) := by
    rcases (M.adjoin_iff _ _ _).mp hi with h|rfl
    · rw [old i h]; exact p.2.2 _ h
    rw [fresh]; exact ⟨preds,step⟩
  refine ⟨fun j a b => inc j (prior.1 _ a b),fun w => (prior.2 w).trans ?_⟩
  refine exists_congr fun j => and_congr_right fun a => and_congr_right fun b => ?_
  rw [old _ (prior.1 _ a b)]

theorem total_graph (M : ZFCModel.{0}) (H : M.obj) :
    ∃ F R, M.Map F H R ∧ M.Onto F H R ∧ ∀ x, M.mem x H → Rule M H F x (M.ev F x) := by
  obtain ⟨D,F,R,p,map,onto,d⟩ := maximal_graph M H
  have same : D = H := by
    refine M.laws.ext _ _ fun x => ⟨p.1 x,?_⟩
    intro hx
    by_contra bad
    obtain ⟨B,b⟩ := M.defineSet H (fun i => ¬ M.mem i D) (by stage16410)
    obtain ⟨i,m,minimal⟩ := M.laws.foundation B (nonempty_set ((b _).mpr ⟨hx,bad⟩))
    obtain ⟨hi,ne⟩ := (b _).mp m
    exact ne ((d i).mpr ⟨hi,enlarge p map hi ne fun j hj ji =>
      Classical.byContradiction fun no => minimal j ji ((b _).mpr ⟨hj,no⟩)⟩)
  subst D
  exact ⟨F,R,map,onto,fun x hx => (p.2.2 x hx).2⟩

end IU16410.Construct.Condense
