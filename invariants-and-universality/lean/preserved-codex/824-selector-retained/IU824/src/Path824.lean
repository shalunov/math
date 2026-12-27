import Registers824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824
universe u v
namespace Path
variable {N : Sets.{u}} {M : Sets.{v}}

def branch (M : Sets.{u}) (X E : M.obj) : Prop :=
  ∃ p, M.Map p M.omega X ∧ ∀ k, nat M k → M.atPair E (M.app p k) (M.app p (M.succ k))

def least (M : Sets.{u}) (S E x y : M.obj) : Prop :=
  M.mem y S ∧ M.atPair E x y ∧ ∀ t, M.mem t y → ¬ (M.mem t S ∧ M.atPair E x t)

def initial (M : Sets.{u}) (S E a g : M.obj) : Prop :=
  M.atPair g M.empty a ∧ ∀ k x y, nat M k → M.atPair g k x →
    least M S E x y → M.atPair g (M.succ k) y

def reaches (M : Sets.{u}) (S E a k x : M.obj) : Prop :=
  ∀ g, initial M S E a g → M.atPair g k x

namespace F
open Syntax
def inc (i j : Nat) : Formula :=
  .all (equiv (.mem 0 (j+1)) (either (.eq 0 (i+1)) (.mem 0 (i+1))))
def first (S E x y : Nat) :=
  both (.mem y S) (both (cell E x y)
    (.all (.imp (.mem 0 (y+1)) (neg (both (.mem 0 (S+1)) (cell (E+1) (x+1) 0))))))
def init (z w S E a g : Nat) :=
  both (cell g z a)
    (.all (.all (.all (.imp (.mem 2 (w+3)) (.imp (cell (g+3) 2 1)
      (.imp (first (S+3) (E+3) 1 0) (someQ (both (inc 3 0) (cell (g+4) 0 1)))))))))
def reach (z w S E a k x : Nat) : Formula :=
  .all (.imp (init (z+1) (w+1) (S+1) (E+1) (a+1) 0) (cell 0 (k+1) (x+1)))
variable (h : ZF M) (s : Nat → M.obj)
include h

theorem inc_ok (i j : Nat) :
    (inc i j).holds M.mem s ↔ s j = M.succ (s i) := by
  simp only [inc,all_ok,equiv_ok,either_ok,eq_ok,mem_ok,push,← h.succ_iff]
  exact ⟨h.ext _ _,fun e x => by rw [e]⟩

theorem first_ok (S E x y : Nat) :
    (first S E x y).holds M.mem s ↔ least M (s S) (s E) (s x) (s y) := by
  simp only [first,both_ok,mem_ok,cell_ok _ h,all_ok,imp_ok,neg_ok,push,least]

theorem init_ok (z w S E a g : Nat) (hz : s z = M.empty) (hw : s w = M.omega) :
    (init z w S E a g).holds M.mem s ↔ initial M (s S) (s E) (s a) (s g) := by
  simp only [init,both_ok,cell_ok _ h,all_ok,imp_ok,mem_ok,first_ok h,some_ok,inc_ok h,
    push,hz,hw,initial,nat,exists_eq_left]

theorem reach_ok (z w S E a k x : Nat) (hz : s z = M.empty) (hw : s w = M.omega) :
    (reach z w S E a k x).holds M.mem s ↔ reaches M (s S) (s E) (s a) (s k) (s x) := by
  rw [reach,all_ok]
  apply forall_congr'
  intro g
  rw [imp_ok,init_ok h (push g s) (z+1) (w+1) _ _ _ _ hz hw,cell_ok _ h]
  rfl
end F

open Syntax
variable (h : ZF M)
include h

theorem min_successor {S E : M.obj} (x : M.obj) (has : ∃ y, M.mem y S ∧ M.atPair E x y) :
    ∃ y, least M S E x y := by
  obtain ⟨T,hT⟩ := h.separation (cell 1 2 0) (push E fun _ => x) S
  have t : ∀ y, M.mem y T ↔ M.mem y S ∧ M.atPair E x y := by
    intro y
    rw [hT,cell_ok _ h]
    rfl
  obtain ⟨y,hy⟩ := has
  obtain ⟨b,hb,m⟩ := h.foundation T (h.ne_empty ((t y).mpr hy))
  exact ⟨b,((t b).mp hb).1,((t b).mp hb).2,fun v hv e => m v hv ((t _).mpr e)⟩

theorem least_unique {S E x y z : M.obj} (sub : M.sub S M.omega)
    (hy : least M S E x y) (hz : least M S E x z) : y = z := by
  rcases h.omega_ord.2.2 _ _ (sub y hy.1) (sub z hz.1) with e | e | e
  · exact e
  · exact False.elim (hz.2.2 _ e ⟨hy.1,hy.2.1⟩)
  · exact False.elim (hy.2.2 _ e ⟨hz.1,hz.2.1⟩)

theorem closure {S E a : M.obj} (sub : M.sub S M.omega) (ha : M.mem a S) :
    ∃ g, initial M S E a g ∧ (∀ k x, M.atPair g k x → nat M k ∧ M.mem x S ∧ reaches M S E a k x) ∧
    ∀ t, M.mem t g → ∃ k x, t = M.ordered k x := by
  let q := someQ (someQ (both (ord 2 1 0)
    (both (.mem 1 4) (both (.mem 0 5) (F.reach 3 4 5 6 7 1 0)))))
  let s := push M.empty (push M.omega (push S (push E fun _ => a)))
  obtain ⟨g,hg⟩ := h.separation q s (M.power (M.power M.omega))
  have spec : ∀ t, q.holds M.mem (push t s) ↔ ∃ k x, t = M.ordered k x ∧
        nat M k ∧ M.mem x S ∧ reaches M S E a k x := by
    intro t
    unfold q
    rw [some_ok]
    apply exists_congr
    intro k
    rw [some_ok]
    apply exists_congr
    intro x
    rw [both_ok,ord_ok _ h,both_ok,mem_ok,both_ok,mem_ok,F.reach_ok h _ _ _ _ _ _ _ _ rfl rfl]
    rfl
  have e : ∀ k x, M.atPair g k x ↔ nat M k ∧ M.mem x S ∧ reaches M S E a k x := by
    intro k x
    unfold Sets.atPair
    rw [hg,spec]
    constructor
    · rintro ⟨_,u,v,t,m⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj t
      exact m
    · exact fun f => ⟨h.ordered_in f.1 (sub _ f.2.1),k,x,rfl,f⟩
  refine ⟨g,⟨(e _ _).mpr ⟨h.zero_nat,ha,fun _ f => f.1⟩,?_⟩,fun k x => (e k x).mp,?_⟩
  · intro k x y hk gx l
    exact (e _ _).mpr ⟨h.succ_nat hk,l.1,
      fun _ u => u.2 k x y hk (((e k x).mp gx).2.2 _ u) l⟩
  · intro t ht
    obtain ⟨k,x,rfl,_⟩ := (spec _).mp ((hg _).mp ht).2
    exact ⟨k,x,rfl⟩

theorem succ_inj {i k : M.obj} (hi : nat M i) (hk : nat M k)
    (e : M.succ i = M.succ k) : i = k := by
  rcases h.omega_ord.2.2 _ _ hi hk with t | t | t
  · exact t
  · have p := (h.step_le hk hi).mpr t
    rw [e] at p
    exact False.elim (h.no_loop _ p)
  · have p := (h.step_le hi hk).mpr t
    rw [e] at p
    exact False.elim (h.no_loop _ p)

theorem every_step {S E a k x g : M.obj} (init : initial M S E a g)
    (r : reaches M S E a k x) (nz : ¬ (k = M.empty ∧ x = a)) :
    ∃ i y, nat M i ∧ M.atPair g i y ∧ least M S E y x ∧ M.succ i = k := by
  apply Classical.byContradiction
  intro n
  obtain ⟨G,hG⟩ := h.separation (neg (.eq 0 1)) (fun _ => M.ordered k x) g
  have e : ∀ i y, M.atPair G i y ↔ M.atPair g i y ∧ ¬ (i = k ∧ y = x) := by
    intro i y
    unfold Sets.atPair
    rw [hG,neg_ok,eq_ok]
    apply and_congr_right
    intro _
    apply not_congr
    exact ⟨h.ordered_inj,fun ⟨a,b⟩ => by rw [a,b]; rfl⟩
  have ig : initial M S E a G := by
    refine ⟨(e _ _).mpr ⟨init.1,fun ⟨e₀,e₁⟩ => nz ⟨e₀.symm,e₁.symm⟩⟩,?_⟩
    intro i y z hi gy yz
    have t := ((e _ _).mp gy).1
    refine (e _ _).mpr ⟨init.2 _ _ _ hi t yz,?_⟩
    rintro ⟨f,rfl⟩
    exact n ⟨i,y,hi,t,yz,f⟩
  exact ((e k x).mp (r G ig)).2 ⟨rfl,rfl⟩

theorem branch_of_serial {S E X : M.obj} (inc : M.sub S X) (sub : M.sub S M.omega)
    (ne : S ≠ M.empty) (serial : ∀ x, M.mem x S → ∃ y, M.mem y S ∧ M.atPair E x y) :
    branch M X E := by
  obtain ⟨a,ha⟩ := h.inhabited_of_ne ne
  obtain ⟨g,init,valid,ran⟩ := closure h (E := E) sub ha
  have tot : ∀ k, nat M k → ∃ x, M.atPair g k x ∧ ∀ y, M.atPair g k y → y = x := by
    let q := someQ (both (cell 2 1 0) (.all (.imp (cell 3 2 0) (.eq 0 1))))
    refine h.omega_induction _ q (fun _ => g) ?_ ?_ ?_
    · intro k
      simp only [q,some_ok,both_ok,cell_ok _ h,all_ok,imp_ok,eq_ok,push]
    · refine ⟨a,init.1,?_⟩
      intro y gy
      apply Classical.byContradiction
      intro n
      obtain ⟨i,_,_,_,_,f⟩ := every_step h init (valid _ _ gy).2.2 (fun e => n e.2)
      exact h.empty_spec i (f ▸ (h.succ_iff i i).mpr (.inl rfl))
    · intro k hk prev
      obtain ⟨x,gx,ux⟩ := prev
      obtain ⟨y,ly⟩ := min_successor h x (serial x (valid _ _ gx).2.1)
      refine ⟨y, init.2 _ _ _ hk gx ly,?_⟩
      intro z gz
      have nonzero : ¬ (M.succ k = M.empty ∧ z = a) :=
        fun e => h.empty_spec k (e.1 ▸ (h.succ_iff k k).mpr (.inl rfl))
      obtain ⟨i,u,hi,gu,lz,f⟩ := every_step h init (valid _ _ gz).2.2 nonzero
      have eq := succ_inj h hi hk f
      subst i
      have eu := ux _ gu
      subst u
      exact least_unique h sub lz ly
  have m : M.Map g M.omega X := by
    apply (h.map_via_cells ..).mpr
    refine ⟨?_,tot⟩
    intro t ht
    obtain ⟨k,x,rfl⟩ := ran t ht
    have val := valid _ _ ht
    exact ⟨k,x,val.1,inc _ val.2.1,rfl⟩
  refine ⟨g,m,?_⟩
  intro k hk
  have gx := (m.2 k hk).2
  obtain ⟨y,ly⟩ := min_successor h _ (serial _ (valid _ _ gx).2.1)
  rw [(h.fmap m (init.2 _ _ _ hk gx ly)).2]
  exact ly.2.1

theorem no_path_of_wf {X E : M.obj} (wf : Rank.wf M X E) : ¬ branch M X E := by
  rintro ⟨g,m,e⟩
  obtain ⟨S,hS⟩ := h.separation (someQ (cell 2 0 1)) (fun _ => g) X
  have eq : ∀ x, M.mem x S ↔ M.mem x X ∧ ∃ i, M.atPair g i x := by
    intro x
    rw [hS]
    simp only [some_ok,cell_ok _ h,push]
  have im : ∀ k, nat M k → M.mem (M.app g k) S :=
    fun k hk => (eq _).mpr ⟨(m.2 k hk).1,k,(m.2 k hk).2⟩
  obtain ⟨x,hx,least'⟩ := wf S (fun _ u => ((eq _).mp u).1)
    (h.ne_empty (im _ h.zero_nat))
  obtain ⟨_,k,gk⟩ := (eq x).mp hx
  obtain ⟨hk,rfl⟩ := h.fmap m gk
  exact least' _ (im _ (h.succ_nat hk)) (e _ hk)

theorem pathless_iff {X E : M.obj} (sub : M.sub X M.omega) :
    ¬ branch M X E ↔ Rank.wf M X E := by
  refine ⟨?_,no_path_of_wf h⟩
  intro none S inc ne
  apply Classical.byContradiction
  intro bad
  apply none
  refine branch_of_serial h inc (fun x hx => sub x (inc x hx)) ne ?_
  intro x hx
  exact Classical.byContradiction fun no => bad ⟨x,hx,fun y hy e => no ⟨y,hy,e⟩⟩

theorem pathless_iff_rank {X E : M.obj} (sub : M.sub X M.omega) :
    ¬ branch M X E ↔ ∃ G, Rank.ranking M X E G :=
  (pathless_iff h sub).trans (Rank.wf_iff_rank h)

omit h in
theorem pathless_absolute (j : Inner N M) {X E : N.obj} (sub : N.sub X N.omega) :
    ¬ branch M (j.i X) (j.i E) ↔ ¬ branch N X E := by
  have sub' : M.sub (j.i X) M.omega := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    exact (j.nat_iff ..).mpr (sub x hx)
  rw [pathless_iff j.outside sub',pathless_iff j.inside sub,j.wf_iff]
end Path
end Brief824
