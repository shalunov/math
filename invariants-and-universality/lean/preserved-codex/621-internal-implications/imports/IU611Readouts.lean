import IU611OrdinalGames

/-! Interpreting Θ, finite-prefix continuity, ordinal determinacy, DCℝ. -/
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

def onto (f a b : Nat) := Formula.all (.imp (.mem 0 (b+1))
  (ex (conj (.mem 0 (a+2)) (T.eq (.app (.var (f+2)) 0) 1))))

def ontoMap (a b : Nat) := ex (conj (func 0 (a+1) (b+1)) (onto 0 (a+1) (b+1)))

@[simp] theorem ontoMapH {s : Nat → M.obj} {a b : Nat} :
    Formula.holds M.mem s (ontoMap a b) ↔ ∃ f, M.Map f (s a) (s b) ∧ M.Onto f (s a) (s b) := by
  simp [ontoMap,onto,Sets.Onto,eval,push]
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  rw [getMap hg hu]

def theta (c t : Nat) := conj (ord t) (conj (neg (blank t)) (conj (neg (ontoMap c t))
  (.all (.imp (.mem 0 (t+1)) (.imp (neg (blank 0)) (ontoMap (c+1) 0))))))

@[simp] theorem thetaH {s : Nat → M.obj} {a b : Nat} :
    Formula.holds M.mem s (theta a b) ↔ IsTheta M (s a) (s b) := by
  simp only [theta,conjH,ordH,negH,blankH,ontoMapH,allH,impH,memH,push,IsTheta,ne_eq]

def continuous (d f ω : Nat) :=
  Formula.all (.imp (func 0 (ω+1) (d+1)) (.all (.imp (.mem 0 (ω+2))
    (ex (conj (.mem 0 (ω+3)) (.all (.imp (func 0 (ω+4) (d+4))
      (.imp (.all (.imp (.mem 0 2) (conj (T.mem (.app 4 0) (.var (d+5)))
        (T.eq (.app 4 0) (.app 1 0)))))
        (.all (.imp (.mem 0 3)
          (conj (T.mem (.app (.app (.var (f+5)) 4) 0) (.var (ω+5)))
            (T.eq (.app (.app (.var (f+5)) 4) 0) (.app (.app (.var (f+5)) 1) 0)))))))))))))

theorem continuousH {s : Nat → M.obj} {d f ω : Nat}
    (hw : s ω = M.omega) (hf : ∀ x, M.Map x M.omega (s d) →
      get M (s f) x = M.app (s f) x ∧ Baire M (M.app (s f) x)) :
    Formula.holds M.mem s (continuous d f ω) ↔ ContinuousReadout M (s d) (s f) := by
  simp only [continuous,allH,impH,funcH,memH,exH,conjH,T.eqH,T.memH,eval,push,hw,
    Through,ContinuousReadout]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  rw [(hf u hu).1,(hf v hv).1]
  apply imp_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [getMap hu (omegaTrans M k hk i hi),getMap hv (omegaTrans M k hk i hi)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [getMap (hf u hu).2 (omegaTrans M n hn i hi),getMap (hf v hv).2 (omegaTrans M n hn i hi)]

def reals (a ω : Nat) := Formula.all (.imp (.mem 0 (a+1)) (func 0 (ω+1) (ω+1)))

/-- Parameters of this formula, in order, are ω, 0, 1, 2. -/
def ordinalClause :=
  let output := Formula.all (.imp (.mem 0 2) (ex (conj (edge 2 1 0) (func 0 7 7))))
  let test := Formula.all (.imp (reals 0 6) (pullbackGame 3 1 0 6 7 8 9))
  let readout := Formula.all (.imp (graphOn 0 1) (.imp output (.imp (continuous 2 0 5) test)))
  let power := Formula.all (.imp (streamSpace 0 1 4) readout)
  ex (ex (conj (streamSpace 1 5 2) (conj (theta 1 0) (.all (.imp (.mem 0 1) power)))))

def params (M : Sets.{u}) := push M.omega (push M.empty (push M.one (env M.two)))

theorem ordinalH (M : Sets.{u}) [Z : ZF M] :
    Formula.holds M.mem (params M) ordinalClause ↔ OrdinalAD M := by
  simp only [ordinalClause,exH,conjH,streamH,thetaH,allH,impH,memH,graphOnH,edgeH,
    funcH,reals,params,env,push,OrdinalAD,Cantor,Baire]
  apply exists_congr
  intro c
  apply exists_congr
  intro θ
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hg
  have eq : (∀ x, M.mem x p → ∃ y, M.atPair f x y ∧ Baire M y) ↔
      (∀ x, M.mem x p → Baire M (M.app f x)) := by
    constructor
    · intro h x hx
      obtain ⟨y,k,t⟩ := h x hx
      exact (val hg k).2 ▸ t
    exact fun h x hx => ⟨_,hg.2 x hx,h x hx⟩
  unfold Baire at eq
  rw [eq]
  apply forall_congr'
  intro h
  have k (x) (hx : M.Map x M.omega d) := getGraph hg ((hp x).mpr hx)
  let σ := push f (push p (push d (push θ (push c (params M)))))
  apply imp_congr
  · exact continuousH (s := σ) (d := 2) (f := 0) (ω := 5) (M := M) rfl
      (fun x hx => ⟨k x hx,h _ ((hp x).mpr hx)⟩)
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  exact pullbackH (s := push a σ) (d := 3) (f := 1) (a := 0) (ω := 6) (o := 7)
    (one := 8) (two := 9) rfl rfl rfl rfl k

def dcClause :=
  let serial := Formula.all (.imp (.mem 0 2) (ex (conj (.mem 0 3) (edge 2 1 0))))
  let step := Formula.all (.imp (.mem 0 5) (ex (ex
    (conj (T.eq 1 (.app 3 2)) (conj (T.eq 0 (.app 3 (.succ 2))) (edge 5 1 0))))))
  let chain := Formula.all (.imp (.mem 0 2) (ex (conj (func 0 4 3)
    (conj (T.eq (.app 0 5) 1) step))))
  Formula.all (.all (.imp (reals 1 2) (.imp (square 0 1) (.imp serial chain))))

theorem dcH (M : Sets.{u}) [Z : ZF M] :
    Formula.holds M.mem (params M) dcClause ↔ DCR M := by
  simp [dcClause,reals,params,eval,push,DCR,Baire]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  apply exists_congr
  intro f
  apply and_congr_right
  intro hf
  rw [getMap hf Z.infinity.1.1]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [getMap hf hn,getMap hf (Z.infinity.1.2 _ hn)]

end F
end IU611
