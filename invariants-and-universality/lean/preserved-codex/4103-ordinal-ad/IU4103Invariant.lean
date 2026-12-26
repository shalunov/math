import IU4103Causal
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}

variable {A : V}

def validStage (w a θ R Q A t : V) := ∀ C, capList w θ a C →
  ∃ j, solved Q a θ R C t j ∧ ∀ k, entry w a θ A t C k ↔ k = j
def prior (w a θ R Q A t : V) := ∀ y, y ∈ t → validStage w a θ R Q A y

def canReachF (Q a θ R C t U : Nat) : F :=
  (ex (ex (both (admF (Q+2) (a+2) (θ+2) (R+2) 1) (both (obeysCapsF (C+2) 1) (both (supF 1 (U+2) 0) (subF (t+2) 0))))))

theorem canReachS (env : Nat → V) (Q a θ R C t U : Nat) :
    sat (canReachF Q a θ R C t U) env ↔ canReach (env Q) (env a) (env θ) (env R) (env C) (env t) (env U) := by
  simp only [canReachF,canReach,exS,andS,admS,obeysCapsS,supS,subS,push]

def coversAtF (Q a θ R C t j : Nat) : F :=
  (.all (.all (.imp (ordF 1) (.imp (subF 1 (t+2)) (.imp (endpointF (t+2) 1) (.imp (subF 0 (θ+2)) (.imp (canReachF (Q+2) (a+2) (θ+2) (R+2) (C+2) 1 0) (.all (.imp (supF (j+3) 1 0) (subF 2 0))))))))))

theorem coversAtS (env : Nat → V) (Q a θ R C t j : Nat) :
    sat (coversAtF Q a θ R C t j) env ↔ coversAt (env Q) (env a) (env θ) (env R) (env C) (env t) (env j) := by
  simp only [coversAtF,coversAt,sat,ordS,subS,endpointS,canReachS,supS,push]

def solvedF (Q a θ R C t j : Nat) : F :=
  (both (competingF Q a θ R C t j) (coversAtF Q a θ R C t j))

theorem solvedS (env : Nat → V) (Q a θ R C t j : Nat) :
    sat (solvedF Q a θ R C t j) env ↔ solved (env Q) (env a) (env θ) (env R) (env C) (env t) (env j) := by
  simp only [solvedF,solved,andS,competingS,coversAtS]

def validStageF (w a θ R Q A t : Nat) : F :=
  (.all (.imp (capListF (w+1) (θ+1) (a+1) 0) (ex (both (solvedF (Q+2) (a+2) (θ+2) (R+2) 1 (t+2) 0) (.all (iffF (entryF (w+3) (a+3) (θ+3) (A+3) (t+3) 2 0) (.eq 0 1)))))))

theorem validStageS (env : Nat → V) (w a θ R Q A t : Nat) :
    sat (validStageF w a θ R Q A t) env ↔ validStage (env w) (env a) (env θ) (env R) (env Q) (env A) (env t) := by
  simp only [validStageF,validStage,sat,capListS,exS,andS,solvedS,iffS,entryS,push]


theorem stageInduction (H : ZF V) (oa : ord a)
    (step : ∀ t, le t a → prior w a θ R Q A t → validStage w a θ R Q A t) :
    validStage w a θ R Q A a := by
  obtain ⟨b,hb⟩ := adjunction H a a
  obtain ⟨D,d⟩ := sep H b (fun y => ¬ validStage w a θ R Q A y)
    (.imp (validStageF 1 2 3 4 5 6 0) .bot)
    (push w (push a (push θ (push R (push Q (fun _ => A))))))
    (by intro; simp only [sat,validStageS,Not,push])
  apply Classical.byContradiction
  intro no
  obtain ⟨t,td,m⟩ := H.2.1 D (fun e => e a ((d a).mpr ⟨(hb a).mpr (.inr rfl),no⟩))
  obtain ⟨tb,k⟩ := (d t).mp td
  have ta := (hb t).mp tb
  exact k (step t ta fun y yt => Classical.byContradiction fun q =>
    m y yt ((d y).mpr ⟨(hb y).mpr (.inl (subOfLe oa ta _ yt)),q⟩))

theorem priorSolved (p : prior w a θ R Q A t) (yt : y ∈ t) (c : capList w θ a C)
    (e : entry w a θ A y C j) : solved Q a θ R C y j := by
  obtain ⟨k,s,h⟩ := p y yt C c
  exact ((h j).mp e).symm ▸ s

theorem priorEq (p : prior w a θ R Q A t) (yt : y ∈ t) (c : capList w θ a C)
    (e : entry w a θ A y C j) (l : entry w a θ A y C k) : j = k := by
  obtain ⟨_,_,h⟩ := p y yt C c
  exact ((h _).mp e).trans ((h _).mp l).symm

theorem capUnique (H : ZF V) {D' : V} (p : capList w θ a D) (q : capList w θ a D')
    (e : adds C D U b) (k : adds C D' U b) : D = D' := by
  have subC {L M : V} (h : capList w θ a L) (r : adds C L U b) (s : adds C M U b) :
      sub L M := by
    intro z hz
    obtain ⟨x,y,_,_,kz⟩ := h.1 _ hz
    obtain ⟨t,ht,kt⟩ := (s x y).mpr ((r x y).mp ⟨z,hz,kz⟩)
    exact pairEq H kt kz ▸ ht
  exact subEq H (subC p e k) (subC q k e)

theorem baseUnique (H : ZF V) (ot : ord t) (h : lastBase t b) (k : lastBase t c) :
    b = c := by
  have no {x y : V} (g : lastBase t x) (l : lastBase t y) (p : x ∈ y) : False := by
    obtain ⟨d,r,u⟩ := l.2.1
    obtain ⟨i,v⟩ := tailExists H x ot
    have e := tailUnique H (g.2.2 y l.1 (ot.2 _ l.1 _ p) i v) r
    exact u x p (e ▸ v)
  rcases comparable H ot h.1 k.1 with (l|l)|l
  · exact (no h k l).elim
  · exact l
  · exact (no k h l).elim

theorem bankEq (H : ZF V) {B' : V} (h : bank J t l θ w B)
    (k : bank J t l θ w B') : B = B' :=
  graphEq H h.1 k.1 fun i y => (h.2 i y).trans (k.2 i y).symm

theorem poolEq (H : ZF V) {J' : V} (h : pool Q a θ R C t J)
    (k : pool Q a θ R C t J') : J = J' := ext H fun i => (h i).trans (k i).symm

theorem rowTableEq (H : ZF V) {W' : V} (h : rows w a θ A t C b e B W)
    (k : rows w a θ A t C b e B W') : W = W' :=
  graphEq H h.1 k.1 fun i y => (h.2 i y).trans (k.2 i y).symm
end IU4103
