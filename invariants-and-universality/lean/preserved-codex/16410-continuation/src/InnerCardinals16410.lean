import Condensation16410
/-! Comparison with ambient ordinals and equipotence. In particular
the two successor ordinals can be selected without assuming choice in L. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {a b k x y f : Obj M}

theorem inner_map_out (m : (inner M a b k).Map f x y) :
    M.Map f.val x.val y.val ∧ ∀ i, mem M i x → (appL M f i).val=M.app f.val i.val := by
  have val (z) (w : M.mem z f.val) :
      ∃ i : Obj M, mem M i x ∧ z=M.ordered i.val (appL M f i).val := by
    obtain ⟨i,h,e⟩ := m.1 ⟨z,inL_down f.2 w⟩ w
    exact ⟨i,h,congrArg (fun t : Obj M => t.val) e⟩
  have eq (i) (h : mem M i x) : (appL M f i).val=M.app f.val i.val := by
    symm;apply M.laws.application _ _ _ (m.2 i h).2
    intro z w
    obtain ⟨j,_,p⟩ := val _ w
    obtain ⟨e,q⟩ := ordered_inj (M := M) p
    rw [Subtype.ext e];exact q
  refine ⟨⟨?_,?_⟩,eq⟩
  · intro z w;obtain ⟨i,h,p⟩ := val _ w;rw [eq _ h] at p;exact ⟨_,h,p⟩
  intro i hi
  let j : Obj M := ⟨i,inL_down x.2 hi⟩
  change M.mem (M.app f.val j.val) y.val ∧ M.atPair f.val j.val (M.app f.val j.val)
  rw [←eq j hi];exact (m.2 j hi)

theorem inner_map_in (a b k : Obj M) (m : M.Map f.val x.val y.val) :
    (inner M a b k).Map f x y := by
  have eq (i : Obj M) (h : M.mem i.val x.val) : (appL M f i).val=M.app f.val i.val := by
    have u := inL_down y.2 (m.2 _ h).1
    rw [appL,dite_eq_left u]
  constructor
  · intro z w;change Obj M at z
    obtain ⟨i,h,e⟩ := m.1 z.val w
    let j : Obj M := ⟨i,inL_down x.2 h⟩
    refine ⟨j,h,Subtype.ext ?_⟩
    change z.val=M.ordered j.val (appL M f j).val
    rw [eq j h];exact e
  intro i hi;change Obj M at i
  change M.mem (appL M f i).val y.val ∧ M.atPair f.val i.val (appL M f i).val
  rw [eq i hi];exact m.2 _ hi

def equiL (M : ZFCModel.{0}) (u v : M.obj) :=
  ∃ f, InL M f ∧ M.Map f u v ∧ M.InjOn f u ∧ M.Onto f u v
def cardL (M : ZFCModel.{0}) (u : M.obj) :=
  M.Ordinal u ∧ ∀ v, M.mem v u → ¬ equiL M v u

theorem inner_equi (a b k x y : Obj M) :
    (inner M a b k).Equinum x y ↔ equiL M x.val y.val := by
  constructor
  · rintro ⟨f,m,p,q⟩; change Obj M at f
    obtain ⟨g,e⟩ := inner_map_out (f := f) (x := x) (y := y) m
    refine ⟨_,f.2,g,?_,?_⟩
    · intro i j hi hj v
      let r : Obj M := ⟨i,inL_down x.2 hi⟩
      let s : Obj M := ⟨j,inL_down x.2 hj⟩
      exact congrArg (fun t : Obj M => t.val) (p r s hi hj (Subtype.ext
        ((e r hi).trans (v.trans (e s hj).symm))))
    intro j hj
    obtain ⟨i,h,w⟩ := q ⟨j,inL_down y.2 hj⟩ hj
    exact ⟨_,h,(e i h).symm.trans (congrArg (fun t : Obj M => t.val) w)⟩
  rintro ⟨u,t,g,p,q⟩
  let f : Obj M := ⟨u,t⟩
  have m := inner_map_in (x := x) (y := y) (f := f) a b k g
  obtain ⟨_,e⟩ := inner_map_out (a := a) (b := b) (k := k) (f := f) (x := x) (y := y) m
  refine ⟨f,m,?_,?_⟩
  · intro i j h l w
    exact Subtype.ext (p _ _ h l ((e i h).symm.trans
      ((congrArg (fun t : Obj M => t.val) w).trans (e j l))))
  intro j hj;change Obj M at j
  obtain ⟨i,h,r⟩ := q j.val hj
  exact ⟨⟨i,inL_down x.2 h⟩,h,Subtype.ext ((e ⟨i,inL_down x.2 h⟩ h).trans r)⟩

theorem inner_card (a b k x : Obj M) : (inner M a b k).Card x ↔ cardL M x.val := by
  refine and_congr (inner_ord _ _ _ _) ?_
  constructor
  · intro g i hi q
    let j : Obj M := ⟨i,inL_down x.2 hi⟩
    exact g j hi ((inner_equi a b k j x).mpr q)
  exact fun g j h q => g _ h ((inner_equi a b k j x).mp q)

theorem cardL_of_card {i : M.obj} (h : M.Card i) : cardL M i :=
  ⟨h.1,fun j m ⟨f,_,a,b,c⟩ => h.2 j m ⟨f,a,b,c⟩⟩

theorem cardL_df {X : Type} {C : M.Ctx X} {u} (l : DF C u) :
    DP C (fun z => cardL M (u z)) := by
  have w := l.up
  have z := l.up.up
  have s := l.up.up.up
  unfold cardL equiL
  apply DP.both (ord_df l);apply DP.every;apply DP.imp (DP.mem (DF.here _) w)
  apply DP.neg;apply DP.some;apply DP.both (inL_df (DF.here _))
  have t : DP (bindC (bindC C)) (fun y => M.Map y.2 y.1.2 (u y.1.1) ∧
      (∀ i j, M.mem i y.1.2 → M.mem j y.1.2 → M.ev y.2 i=M.ev y.2 j → i=j) ∧
      ∀ j, M.mem j (u y.1.1) → ∃ i, M.mem i y.1.2 ∧ M.ev y.2 i=j) := by stage16410
  apply t.congr
  intro y
  apply and_congr_right; intro m
  apply and_congr
  · unfold Sets.InjOn
    exact forall_congr' fun i => forall_congr' fun j =>
      imp_congr_right fun a => imp_congr_right fun b => by rw [ev_map m a,ev_map m b]
  unfold Sets.Onto
  exact forall_congr' fun j => imp_congr_right fun _ => exists_congr fun i =>
    and_congr_right fun a => by rw [ev_map m a]
end IU16410.Construct
