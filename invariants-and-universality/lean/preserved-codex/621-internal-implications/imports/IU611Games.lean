import IU611Recover

/-! In the original membership language: the two-column natural game,
including both causality conditions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}
variable {a r d g t e i j : M.obj}

namespace F
def square (a b : Nat) :=
  Formula.all (.imp (.mem 0 (a+1)) (ex (ex (conj (.mem 1 (b+3))
    (conj (.mem 0 (b+3)) (op 2 1 0))))))

@[simp] theorem squareH {s : Nat → M.obj} {i j : Nat} :
    Formula.holds M.mem s (square i j) ↔ Square M (s i) (s j) := by
  simp [square,Square,push]

def streamSpace (a b ω : Nat) :=
  Formula.all (iffP (.mem 0 (a+1)) (func 0 (ω+1) (b+1)))

@[simp] theorem streamH {s : Nat → M.obj} {i j k : Nat} :
    Formula.holds M.mem s (streamSpace i j k) ↔ ∀ x, M.mem x (s i) ↔ M.Map x (s k) (s j) := by
  simp [streamSpace,push]

def causal (b f ω : Nat) (first : Bool) :=
  Formula.all (.imp (.mem 0 (ω+1)) (.all (.all (.imp (.mem 1 (b+3)) (.imp (.mem 0 (b+3))
    (.imp (.all (.imp (T.mem 0 (if first then 3 else .succ 3)) (T.eq (.app 2 0) (.app 1 0))))
      (T.eq (.app (.app (.var (f+3)) 1) 2) (.app (.app (.var (f+3)) 0) 2))))))))

theorem causalH {s : Nat → M.obj} {b f ω : Nat} {first : Bool}
    (hw : s ω = M.omega) (hb : Space M (s b)) (hf : M.Map (s f) (s b) (s b)) :
    Formula.holds M.mem s (causal b f ω first) ↔ Causal M (s b) (s f) first := by
  have eq (t : Nat → M.obj) :
      T.eval M t (if first then 3 else .succ 3) = if first then t 3 else M.succ (t 3) := by
    cases first <;> rfl
  simp only [causal,allH,impH,memH,T.memH,T.eqH,eq,eval,push,hw,Causal]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hu
  apply forall_congr'
  intro hv
  rw [getMap hf hu,getMap hf hv,getMap ((hb _).mp (hf.2 _ hu).1) hn,
    getMap ((hb _).mp (hf.2 _ hv).1) hn]
  apply imp_congr_left
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hj' : M.mem j M.omega := by
    split at hj
    · exact omegaTrans M _ hn _ hj
    exact omegaTrans M _ (z.infinity.1.2 _ hn) _ hj
  rw [getMap ((hb _).mp hu) hj',getMap ((hb _).mp hv) hj']

def gameClause (a b ω : Nat) (first : Bool) :=
  ex (conj (func 0 (b+1) (b+1)) (conj (causal (b+1) 0 (ω+1) first)
    (.all (.imp (.mem 0 (b+2)) (ex (conj (edge 2 1 0)
       (if first then edge (a+3) 0 1 else neg (edge (a+3) 1 0))))))))

def gameAD (ω : Nat) :=
  Formula.all (.imp (streamSpace 0 (ω+1) (ω+1)) (.all (.imp (square 0 1)
    (disj (gameClause 0 1 (ω+2) true) (gameClause 0 1 (ω+2) false)))))

theorem gameH (s : Nat → M.obj) (ω : Nat) (hw : s ω = M.omega) :
    Formula.holds M.mem s (gameAD ω) ↔ AD M := by
  simp only [gameAD,allH,impH,streamH,squareH,disjH,push,hw,AD,Space,Baire]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  apply or_congr
  all_goals
    simp only [gameClause,exH,conjH,funcH,allH,impH,memH,edgeH,push,
      Bool.false_eq_true,ite_false,ite_true,negH]
    apply exists_congr
    intro f
    apply and_congr_right
    intro hf
    rw [causalH (M := M) (s := push f (push a (push b s))) (b := 2) (f := 0)
      (ω := ω+3) hw hb hf]
    apply and_congr Iff.rfl
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    constructor
    · rintro ⟨t,k,h⟩
      rw [(val (graph hf) k).2] at h
      exact h
    exact fun h => ⟨_,(hf.2 _ hx).2,h⟩

end F
end IU611
