import UnionForward824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.UnionCode
open Indexed
universe u
variable {M : Sets.{u}} (h : ZF M)

def gate (M : Sets.{u}) (i : O M) :=
  ∃ a k, idx M a k i.val ∧ ¬ M.mem a M.two

def expand (E : M.obj) : Lists M where
  X := fun i k => i = pair h (three h) (pair h (zero h) k)
  Y := fun i k => i = pair h (three h) (pair h (one h) k)
  pos := liftEdge h (four h) (three h) (Arc M E)
  neg := liftEdge h (three h) (four h) (fun i j => i = j ∧ gate M i)
  out := fun k i => i = pair h (three h) (pair h (two h) k)

theorem doubleTag (a b : O M) :
    RelIn M (fun i k => i = pair h a (pair h b k)) := by
  obtain ⟨E,t⟩ := tag h a (tag h b (diag h))
  refine ⟨E,fun i k => (t i k).trans ?_⟩
  constructor
  · rintro ⟨x,rfl,y,rfl,rfl⟩
    rfl
  · exact fun p => ⟨_,p,_,rfl,rfl⟩

theorem gate_ok (a k : O M) : gate M (pair h a k) ↔ ¬ M.mem a.val M.two := by
  constructor
  · rintro ⟨i,j,u,n⟩
    rw [← (Address.unique h u (Indexed.index h a k)).1]
    exact n
  · exact fun n => ⟨_,_,Indexed.index h a k,n⟩

open Syntax
include h in
theorem gateIn : RelIn M (fun i j => i = j ∧ gate M i) := by
  refine rel_by h _ (both (.eq 1 0)
    (someQ (someQ (both (Syntax.index 5 1 0 3) (neg (.mem 1 6))))))
    (push M.omega fun _ => M.two) ?_
  intro x y t
  rw [both_ok,eq_ok,some_ok]
  apply and_congr
  · exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  apply exists_congr
  intro a
  rw [some_ok]
  apply exists_congr
  intro k
  rw [both_ok,index_ok h _ _ _ _ _ rfl,neg_ok,mem_ok]
  rfl

theorem expanded {E : M.obj} (wf : WF M (Arc M E)) :
    stored (expand h E) ∧ valid (expand h E) := by
  refine ⟨⟨doubleTag h _ _,doubleTag h _ _,tagged h _ _ (raw _),
    tagged h _ _ (gateIn h),flip h (doubleTag h _ _)⟩,?_,?_⟩
  · apply wf_layout h wf
    intro a i b j e
    simp only [deps,expand,lift_iff] at e
    grind
  · exact fun _ => ⟨_,rfl,fun _ e => e⟩

theorem main_row {E x y W : M.obj} (sol : solves (expand h E) x y W) (a k : O M) :
    Holds M W (pair h (three h) (pair h a k)) ↔
    (a = zero h ∧ onBit M x k) ∨ (a = one h ∧ onBit M y k) ∨
    (¬ M.mem a.val M.two ∧ ¬ Holds M W (pair h (four h) (pair h a k))) := by
  rw [sol.2,clause]
  have u := numbers h
  constructor
  · rintro (⟨j,t,b⟩|⟨j,t,b⟩|⟨j,t,_⟩|⟨j,t,n⟩)
    · obtain ⟨eq,rfl⟩ := (pair_eq h).mp ((pair_eq h).mp t).2
      exact .inl ⟨eq,b⟩
    · obtain ⟨eq,rfl⟩ := (pair_eq h).mp ((pair_eq h).mp t).2
      exact .inr (.inl ⟨eq,b⟩)
    · obtain ⟨i,t',_⟩ := t
      exact False.elim (u.2.2.2.2.2.2.2.2.2 ((pair_eq h).mp t').1)
    · obtain ⟨i,t',l,rfl,e,gi⟩ := t
      have q := ((pair_eq h).mp t').2
      subst l
      subst i
      exact .inr (.inr ⟨(gate_ok h a k).mp gi,n⟩)
  · rintro (⟨rfl,b⟩|⟨rfl,b⟩|⟨g,n⟩)
    · exact .inl ⟨k,rfl,b⟩
    · exact .inr (.inl ⟨k,rfl,b⟩)
    · exact .inr (.inr (.inr ⟨_,⟨_,rfl,_,rfl,rfl,(gate_ok h a k).mpr g⟩,n⟩))

theorem other_row {E x y W : M.obj} (sol : solves (expand h E) x y W) (i : O M) :
    Holds M W (pair h (four h) i) ↔
      ∃ j, Arc M E i j ∧ Holds M W (pair h (three h) j) := by
  rw [sol.2,clause]
  have ne : four h ≠ three h := by have u := numbers h; grind
  constructor
  · rintro (⟨k,t,_⟩|⟨k,t,_⟩|⟨k,t,b⟩|⟨k,t,_⟩)
    · exact False.elim (ne ((pair_eq h).mp t).1)
    · exact False.elim (ne ((pair_eq h).mp t).1)
    · obtain ⟨a,t',l,rfl,e⟩ := t
      have q := ((pair_eq h).mp t').2
      subst a
      exact ⟨l,e,b⟩
    · obtain ⟨a,t',_⟩ := t
      exact False.elim (ne ((pair_eq h).mp t').1)
  · rintro ⟨j,t,b⟩
    exact .inr (.inr (.inl ⟨_,⟨_,rfl,_,rfl,t⟩,b⟩))

theorem recovered {E p x y W : M.obj} (sol : solves (expand h E) x y W)
    (re : ∀ i j : O M, edge M p i.val j.val ↔ Arc M E i j) :
    ∃ V, Circuit.correct M p x y V ∧ ∀ i, Holds M V i ↔ Holds M W (pair h (three h) i) := by
  obtain ⟨V,sub,v⟩ := sectionIn h (three h) W
  refine ⟨V,⟨sub,?_⟩,v⟩
  intro a k i pidx
  have na := pidx.1
  have nk := pidx.2.1
  let A : O M := ⟨a,na⟩
  let K : O M := ⟨k,nk⟩
  have ei : i = (pair h A K).val := Address.index_unique h pidx (Indexed.index h A K)
  rw [ei]
  have obs : (¬ ∃ j, Arc M E (pair h A K) j ∧ Holds M W (pair h (three h) j)) ↔
      ∀ l, edge M p (pair h A K).val l → ¬ M.mem l V := by
    constructor
    · intro n l e t
      let j : O M := ⟨l,sub l t⟩
      exact n ⟨j,(re _ j).mp e,(v j).mp t⟩
    · rintro n ⟨j,e,t⟩
      exact n _ ((re _ _).mpr e) ((v _).mpr t)
  have z : A = zero h ↔ a = M.empty := ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  have o : A = one h ↔ a = M.one := ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  exact (v _).trans ((main_row h sol A K).trans (by rw [other_row h sol,obs,z,o];rfl))

end Brief824.UnionCode
