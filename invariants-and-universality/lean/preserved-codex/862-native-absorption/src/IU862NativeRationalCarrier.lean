import IU862NativeRationalFractions

/-! One physical choice of rational codes, order graph, and nonnegative
lower cut carrier for the exact IU823FO.Model. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4600000
set_option maxRecDepth 5900

local infixl:70 " *ₘ " => times

def qCode (q : QPos M) : M.obj := (cp q.num q.den).v

def RatLive (M : Model.{u}) (x : M.obj) := M.mem x M.omega ∧
  0 < lo (asN M x) ∧ 0 < hi (asN M x)

def PositiveQ (M : Model.{u}) := collect M (RatLive M)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dRatLive {x : Γ → M.obj} (dx : V A x) : D A (fun t => RatLive M (x t)) :=
  (dx.mem (V.const M.omega)).and (((Num.const 0).lt (Num.norm dx).lo).and
    ((Num.const 0).lt (Num.norm dx).hi))

theorem positiveQ_spec (x : M.obj) : M.mem x (PositiveQ M) ↔ RatLive M x := by
  apply collect_spec
  obtain ⟨Q,q⟩ := sep M.omega (dRatLive (V.root M))
  exact ⟨Q,fun x => (q x).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩⟩

def qReadNum (M : Model.{u}) (x : M.obj) :=
  if RatLive M x then lo (asN M x) else (1 : N M)

def qReadDen (M : Model.{u}) (x : M.obj) :=
  if RatLive M x then hi (asN M x) else (1 : N M)

def qRead (M : Model.{u}) (x : M.obj) : QPos M :=
  ⟨qReadNum M x,qReadDen M x,by unfold qReadNum; split; exact (‹RatLive M x›).2.1; exact next 0,
    by unfold qReadDen; split; exact (‹RatLive M x›).2.2; exact next 0⟩

theorem numQReadNum {x : Γ → M.obj} (dx : V A x) : Num A (fun t => qReadNum M (x t)) :=
  Num.cond (dRatLive dx) (Num.norm dx).lo (Num.const 1)

theorem numQReadDen {x : Γ → M.obj} (dx : V A x) : Num A (fun t => qReadDen M (x t)) :=
  Num.cond (dRatLive dx) (Num.norm dx).hi (Num.const 1)

theorem qCode_mem (q : QPos M) : M.mem (qCode q) (PositiveQ M) := by
  apply (positiveQ_spec _).mpr
  refine ⟨(cp q.num q.den).ok,?_⟩
  simpa only [qCode,asN_v,lo_cp,hi_cp] using And.intro q.num_pos q.den_pos

theorem qRead_code (q : QPos M) : qRead M (qCode q) = q := by
  have h := (positiveQ_spec _).mp (qCode_mem q)
  cases q with
  | mk n d hn hd =>
    change RatLive M (cp n d).v at h
    unfold qRead
    simp only [qReadNum,qReadDen,qCode,ite_eq_left h,asN_v,lo_cp,hi_cp]

theorem qCode_read {x : M.obj} (h : M.mem x (PositiveQ M)) : qCode (qRead M x) = x := by
  have d := (positiveQ_spec _).mp h
  unfold qCode qRead
  simp only [qReadNum,qReadDen,ite_eq_left d,cp_undo_internal]
  unfold asN
  split
  · rfl
  · rename_i h
    exact (h d.1).elim

theorem dObjQLt {x y : Γ → M.obj} (dx : V A x) (dy : V A y) :
    D A (fun t => QLt (qRead M (x t)) (qRead M (y t))) :=
  (numTimes (numQReadNum dx) (numQReadDen dy)).lt
    (numTimes (numQReadNum dy) (numQReadDen dx))

def FractionOrder (M : Model.{u}) := collect M fun z =>
  M.mem z (ProdObj M (PositiveQ M) (PositiveQ M)) ∧ QLt (qRead M (First M z)) (qRead M (Second M z))

theorem fractionOrder_spec (x : M.obj) : M.mem x (FractionOrder M) ↔
    M.mem x (ProdObj M (PositiveQ M) (PositiveQ M)) ∧ QLt (qRead M (First M x)) (qRead M (Second M x)) :=
  collect_spec _ (sep _ (dObjQLt (vFirst (V.root M)) (vSecond (V.root M)))) _

theorem fractionOrder_cmp (a b : QPos M) :
    BeforeCut M (FractionOrder M) (qCode a) (qCode b) ↔ QLt a b := by
  unfold BeforeCut
  rw [fractionOrder_spec,first_ord,second_ord,qRead_code,qRead_code,
    and_iff_right (pair_mem (qCode_mem a) (qCode_mem b))]

theorem fractionOrder_cmp_read {a b : M.obj} (ha : M.mem a (PositiveQ M)) (hb : M.mem b (PositiveQ M)) :
    BeforeCut M (FractionOrder M) a b ↔ QLt (qRead M a) (qRead M b) := by
  have e := fractionOrder_cmp (qRead M a) (qRead M b)
  rwa [qCode_read ha,qCode_read hb] at e

theorem fractionOrder_dense (M : Model.{u}) : DenseCutOrder M (PositiveQ M) (FractionOrder M) := by
  constructor
  · intro a b c ha hb hc x y
    exact (fractionOrder_cmp_read ha hc).mpr
      (qLt_trans ((fractionOrder_cmp_read ha hb).mp x) ((fractionOrder_cmp_read hb hc).mp y))
  · intro a b ha hb ab
    obtain ⟨c,l,r⟩ := q_dense ((fractionOrder_cmp_read ha hb).mp ab)
    refine ⟨qCode c,qCode_mem c,?_,?_⟩
    · exact (fractionOrder_cmp_read ha (qCode_mem c)).mpr (by rwa [qRead_code])
    · exact (fractionOrder_cmp_read (qCode_mem c) hb).mpr (by rwa [qRead_code])

def NumberCuts (M : Model.{u}) := CutCarrier M (PositiveQ M) (FractionOrder M)

def cutHas (A : M.obj) (r : QPos M) := M.mem (qCode r) A

theorem numerical_cut_spec (A : M.obj) :
    M.mem A (NumberCuts M) ↔ LowerCut M (PositiveQ M) (FractionOrder M) A :=
  cutCarrier_spec _ _ _

theorem numerical_cut_ext {A B : M.obj} (ha : M.mem A (NumberCuts M)) (hb : M.mem B (NumberCuts M))
    (h : ∀ q : QPos M, cutHas A q ↔ cutHas B q) : A = B := by
  apply M.ext
  intro x
  have aa := (numerical_cut_spec _).mp ha
  have bb := (numerical_cut_spec _).mp hb
  constructor
  · intro a
    have e := qCode_read (aa.1 x a)
    have a' : cutHas A (qRead M x) := by rwa [cutHas,e]
    have b' := (h (qRead M x)).mp a'
    rwa [cutHas,e] at b'
  · intro b
    have e := qCode_read (bb.1 x b)
    have b' : cutHas B (qRead M x) := by rwa [cutHas,e]
    have a' := (h (qRead M x)).mpr b'
    rwa [cutHas,e] at a'

theorem numerical_cut_down {A : M.obj} (h : M.mem A (NumberCuts M)) {p q : QPos M}
    (c : cutHas A q) (l : QLt p q) : cutHas A p :=
  ((numerical_cut_spec _).mp h).2.1 _ _ (qCode_mem p) c ((fractionOrder_cmp _ _).mpr l)

theorem numerical_cut_round {A : M.obj} (h : M.mem A (NumberCuts M)) {p : QPos M}
    (b : cutHas A p) : ∃ q : QPos M, cutHas A q ∧ QLt p q := by
  have c := (numerical_cut_spec _).mp h
  obtain ⟨q,z,l⟩ := c.2.2 _ b
  have e := c.1 q z
  refine ⟨qRead M q,by rwa [cutHas,qCode_read e],?_⟩
  exact (fractionOrder_cmp _ _).mp (by rwa [qCode_read e])

theorem numerical_cut_congr {A : M.obj} (h : M.mem A (NumberCuts M)) {a b : QPos M}
    (e : QEq a b) : cutHas A a ↔ cutHas A b := by
  constructor
  · intro z
    obtain ⟨c,zc,l⟩ := numerical_cut_round h z
    exact numerical_cut_down h zc ((qEq_lt_left e).mp l)
  · intro z
    obtain ⟨c,zc,l⟩ := numerical_cut_round h z
    exact numerical_cut_down h zc ((qEq_lt_left e).mpr l)

theorem numerical_zero (M : Model.{u}) : M.mem M.empty (NumberCuts M) :=
  (numerical_cut_spec _).mpr ⟨fun x e => (M.empty_spec x e).elim,
    fun _ b _ h _ => (M.empty_spec b h).elim,fun a h => (M.empty_spec a h).elim⟩

def RationalCut (M : Model.{u}) (q : QPos M) :=
  collect M fun x => M.mem x (PositiveQ M) ∧ QLt (qRead M x) q

theorem rationalCut_spec (q : QPos M) (x : M.obj) :
    M.mem x (RationalCut M q) ↔ M.mem x (PositiveQ M) ∧ QLt (qRead M x) q := by
  apply collect_spec
  apply sep (PositiveQ M)
  have d := dObjQLt (V.root M) (V.const (qCode q))
  exact d.congr (fun _ => by rw [qRead_code])

theorem rationalCut_has (q r : QPos M) : cutHas (RationalCut M q) r ↔ QLt r q := by
  unfold cutHas
  rw [rationalCut_spec,qRead_code,and_iff_right (qCode_mem r)]

theorem rationalCut_mem (q : QPos M) : M.mem (RationalCut M q) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  refine ⟨fun _ x => ((rationalCut_spec _ _).mp x).1,?_,?_⟩
  · intro a b ha hb l
    have g := (rationalCut_spec _ _).mp hb
    exact (rationalCut_spec _ _).mpr ⟨ha,qLt_trans ((fractionOrder_cmp_read ha g.1).mp l) g.2⟩
  · intro a x
    obtain ⟨ma,l⟩ := (rationalCut_spec _ _).mp x
    obtain ⟨b,r,s⟩ := q_dense l
    exact ⟨qCode b,(rationalCut_has _ _).mpr s,
      (fractionOrder_cmp_read ma (qCode_mem b)).mpr (by simpa only [qRead_code] using r)⟩

def CutOne (M : Model.{u}) := RationalCut M (qOne M)

theorem cutOne_mem (M : Model.{u}) : M.mem (CutOne M) (NumberCuts M) := rationalCut_mem (qOne M)

end IU862.Native.Arithmetic
end
