import IU611Borel

/-! The exact proposition in the first-order membership interpreter.
The equivalence of presentations below is a syntax result only. -/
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

def wellOrder (r a : Nat) : Formula :=
  let irr := Formula.all (.imp (.mem 0 (a+1)) (neg (edge (r+1) 0 0)))
  let tr := Formula.all (.all (.all (.imp (.mem 2 (a+3))
    (.imp (.mem 1 (a+3)) (.imp (.mem 0 (a+3))
      (.imp (edge (r+3) 2 1) (.imp (edge (r+3) 1 0) (edge (r+3) 2 0))))))))
  let total := Formula.all (.all (.imp (.mem 1 (a+2)) (.imp (.mem 0 (a+2))
    (disj (.eq 1 0) (disj (edge (r+2) 1 0) (edge (r+2) 0 1))))))
  let wf := Formula.all (.imp (sub 0 (a+1)) (.imp (neg (blank 0)) (ex (conj (.mem 0 1)
    (.all (.imp (.mem 0 2) (neg (edge (r+3) 0 1))))))))
  conj (square r a) (conj irr (conj tr (conj total wf)))

@[simp] theorem wellOrderH {s : Nat → M.obj} {r a : Nat} :
    Formula.holds M.mem s (wellOrder r a) ↔ WellOrder M (s r) (s a) := by
  simp only [wellOrder,conjH,squareH,allH,impH,memH,negH,edgeH,disjH,eqH,
    subH,blankH,exH,push,WellOrder,ne_eq]

def simultaneous (s : Nat) :=
  ex (conj (graphOn 0 (s+1)) (.all (.imp (.mem 0 (s+2))
    (ex (conj (tc 1 0) (ex (conj (edge 3 2 0) (wellOrder 0 1))))))))

@[simp] theorem simultaneousH {s : Nat → M.obj} {i : Nat} :
    Formula.holds M.mem s (simultaneous i) ↔ Simultaneous M (s i) := by
  simp only [simultaneous,exH,conjH,graphOnH,allH,impH,memH,tcH,edgeH,wellOrderH,
    push,Simultaneous]
  apply exists_congr
  intro h
  apply and_congr_right
  intro hh
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,he,hr⟩
    exact (val hh he).2 ▸ hr
  exact fun k => ⟨_,hh.2 _ hx,k⟩

def subHC (a ω : Nat) := Formula.all (.imp (.mem 0 (a+1))
  (ex (conj (tc 1 0) (le 0 (ω+2)))))

theorem subHCH {s : Nat → M.obj} {i ω : Nat} (hw : s ω = M.omega) :
    Formula.holds M.mem s (subHC i ω) ↔ SubHC M (s i) := by
  simp [subHC,SubHC,HC,hw,push]

def quotientF (c q ω : Nat) := Formula.all
  (iffP (.mem 0 (q+1)) (ex (conj (.mem 0 (c+2)) (orbit 1 (c+2) 0 (ω+2)))))

theorem quotientH {s : Nat → M.obj} {i j ω : Nat} (hw : s ω = M.omega)
    (hc : Cantor M (s i)) :
    Formula.holds M.mem s (quotientF i j ω) ↔ Quotient M (s i) (s j) := by
  simp only [quotientF,allH,iffH,memH,exH,conjH,push,Quotient]
  apply forall_congr'
  intro a
  apply iff_congr Iff.rfl
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  exact orbitH (s := push x (push a s)) (x := 0) (a := 1) (c := i+2) (ω := ω+2) hc hx hw

def qhcParams (M : Sets.{u}) := push M.omegaOne (params M)

/-- The original statement with the parameters ω₁, ω, 0, 1, 2. -/
def qhc : Formula :=
  let body := Formula.all (.imp (subHC 0 5)
    (conj (iffP (neg (le 2 0)) (simultaneous 0)) (iffP (simultaneous 0) (le 0 1))))
  let target := Formula.all (iffP (.mem 0 1) (conj (sub 0 4) (le 0 5)))
  let attainment := conj (subHC 0 4) (conj (neg (le 1 0))
    (conj (simultaneous 0) (conj (le 0 0) body)))
  ex (ex (ex (conj (streamSpace 2 7 4) (conj (quotientF 2 1 4) (conj target attainment)))))

theorem statementH (M : Sets.{u}) [Z : ZF M] :
    Formula.holds M.mem (qhcParams M) qhc ↔ QHC M := by
  simp only [qhc,exH,conjH,streamH,allH,iffH,impH,memH,subH,leH,simultaneousH,
    negH,qhcParams,params,push,env,QHC,Cantor,IsW]
  apply exists_congr
  intro c
  apply exists_congr
  intro q
  apply exists_congr
  intro w
  apply and_congr_right
  intro hc
  let s := push w (push q (push c (qhcParams M)))
  apply and_congr (quotientH (s := s) (ω := 4) (i := 2) (j := 1) rfl hc)
  apply and_congr Iff.rfl
  apply and_congr (subHCH (s := s) (ω := 4) (i := 0) rfl)
  iterate 3
    apply and_congr Iff.rfl
  apply forall_congr'
  intro a
  exact imp_congr (subHCH (s := push a s) (ω := 5) (i := 0) rfl) Iff.rfl

end F
end IU611
