import Selector824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- Environments on one set-sized level, using internal finite ordinals. -/
def env (M : Sets.{u}) (X s : M.obj) := ∃ n, nat M n ∧ M.Map s n X
def cons (M : Sets.{u}) (X s x t : M.obj) :=
  env M X t ∧ M.atPair t M.empty x ∧
  ∀ i, nat M i → ∀ y, (M.atPair t (M.succ i) y ↔ M.atPair s i y)

def cup (M : Sets.{u}) (a b : M.obj) := M.sUnion (M.pair a b)
def prodBound (M : Sets.{u}) (a b : M.obj) := M.power (M.power (cup M a b))

namespace F
def envF (w X s : Nat) := someQ (both (.mem 0 (w+1)) (mapGraph (s+1) 0 (X+1)))
def consF (w z X s x t : Nat) := both (envF w X t) (both (cell t z x)
  (.all (.imp (.mem 0 (w+1)) (.all (.all (.imp (Path.F.inc 2 1)
    (equiv (cell (t+3) 1 0) (cell (s+3) 2 0))))))))

include h
theorem env_ok (v : Nat → M.obj) (w X s : Nat) (a : v w = M.omega) :
    (envF w X s).holds M.mem v ↔ env M (v X) (v s) := by
  simp only [envF,some_ok,both_ok,mem_ok,mapGraph_ok h,push,a,env,nat]

theorem cons_ok (v : Nat → M.obj) (w z X s x t : Nat)
    (a : v w = M.omega) (b : v z = M.empty) :
    (consF w z X s x t).holds M.mem v ↔ cons M (v X) (v s) (v x) (v t) := by
  rw [consF,both_ok,env_ok h _ _ _ _ a]
  simp only [both_ok,cell_ok _ h,all_ok,imp_ok,equiv_ok,Path.F.inc_ok h _,mem_ok,push,a,b]
  unfold cons nat
  grind
end F

include h
theorem cup_ok (a b x : M.obj) : M.mem x (cup M a b) ↔ M.mem x a ∨ M.mem x b := by
  rw [cup,h.union_spec]
  constructor
  · rintro ⟨u,t,e⟩
    rcases (h.pair_spec ..).mp t with rfl|rfl
    · exact .inl e
    · exact .inr e
  · rintro (t|t)
    · exact ⟨_,(h.pair_spec ..).mpr (.inl rfl),t⟩
    · exact ⟨_,(h.pair_spec ..).mpr (.inr rfl),t⟩

theorem bounded_pair {a b x y : M.obj} (u : M.mem x a) (v : M.mem y b) :
    M.mem (M.ordered x y) (prodBound M a b) :=
  h.ordered_in ((cup_ok h ..).mpr (.inl u)) ((cup_ok h ..).mpr (.inr v))

theorem env_bound {X s : M.obj} (u : env M X s) :
    M.mem s (M.power (prodBound M M.omega X)) := by
  obtain ⟨n,t,g⟩ := u
  apply (h.power_spec ..).mpr
  intro p m
  obtain ⟨a,b,c,d,rfl⟩ := ZF.range_of_map g m
  exact bounded_pair h (h.lt_nat t c) d

theorem nil_env (X : M.obj) : env M X M.empty :=
  ⟨_,h.zero_nat,fun i v => False.elim (h.empty_spec i v),fun i v => False.elim (h.empty_spec i v)⟩

theorem cases_nat {i : M.obj} (u : nat M i) :
    i = M.empty ∨ ∃ j, nat M j ∧ i = M.succ j := by
  refine h.omega_induction (fun i => i = M.empty ∨ ∃ j, nat M j ∧ i = M.succ j)
    (either (.eq 0 1) (someQ (both (.mem 0 3) (Path.F.inc 0 1)))) (push M.empty fun _ => M.omega)
    ?_ (.inl rfl) (fun j t _ => .inr ⟨j,t,rfl⟩) _ u
  intro x
  simp only [either_ok,eq_ok,some_ok,both_ok,mem_ok,Path.F.inc_ok h _,push,nat]
end Brief824.Relative
