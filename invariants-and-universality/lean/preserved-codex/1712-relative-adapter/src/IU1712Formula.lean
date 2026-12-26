import IU1712Syntax
/-! Graph and map predicates in the finite membership language of
IUActualGroundForcing. A relation R codes a map by restriction. Both
coordinate projections are single-valued, even on unused entries.
A partial family has at most one host per budget slot. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing IUActualGroundForcing.Membership MixedBV.Ground ZFSet

def Match (N R : ZFSet.{u}) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, ∀ w ∈ N,
    pair x y ∈ R → pair z w ∈ R → (x = z ↔ y = w)

def Into (N X Y : ZFSet.{u}) : Prop :=
  ∃ R ∈ N, Match N R ∧ ∀ x ∈ X, ∃ y ∈ Y, pair x y ∈ R

def Shape (V D : ZFSet.{u}) : Prop :=
  (∀ e ∈ D, ∃ x ∈ V, ∃ y ∈ V, e = pair x y) ∧
  ∀ x ∈ V, ∀ y ∈ V, pair x y ∈ D → x ≠ y ∧ pair y x ∈ D

def Cap (N L V D : ZFSet.{u}) : Prop :=
  ∀ x ∈ V, ∃ a ∈ L, ∃ R ∈ N, Match N R ∧
    ∀ z ∈ V, pair x z ∈ D → ∃ i ∈ a, pair z i ∈ R

/-- Finite leaf test as in MixedBV.Wood.Acyclic. -/
def Leaves (N O V D : ZFSet.{u}) : Prop :=
  ∀ X ∈ N, (∀ x ∈ X, x ∈ V) → (∃ n ∈ O, Into N X n) → (∃ x ∈ X, x = x) →
    ∃ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, pair x y ∈ D → pair x z ∈ D → y = z

def Legal (m : Arrow) (N O L V D : ZFSet.{u}) : Prop :=
  Shape V D ∧ Cap N L V D ∧
    match m with
    | .forest => Leaves N O V D
    | _ => D = D

/-- A finite descent certificate. A vertex at level i is the starting
vertex or has a predecessor at a strictly smaller level. -/
def Steps (N D n x y : ZFSet.{u}) : Prop :=
  ∃ W ∈ N, (∃ i ∈ n, pair i y ∈ W) ∧
    ∀ i ∈ N, ∀ z ∈ N, pair i z ∈ W →
      z = x ∨ ∃ j ∈ i, ∃ t ∈ N, pair j t ∈ W ∧ pair t z ∈ D

def Back (N V D x T H y : ZFSet.{u}) : Prop :=
  ∃ R ∈ N, Match N R ∧ ∀ w ∈ T, pair y w ∈ H →
    ∃ z ∈ V, pair x z ∈ D ∧ pair w z ∈ R

def MapTest (m : Arrow) (N O V D T H E : ZFSet.{u}) : Prop :=
  Match N E ∧ (∀ x ∈ V, ∃ y ∈ T, pair x y ∈ E) ∧
    ∀ x ∈ V, ∀ y ∈ T, pair x y ∈ E →
      (match m with
       | .ordinary => x = x
       | _ => Back N V D x T H y) ∧
      ∀ z ∈ V, ∀ w ∈ T, pair z w ∈ E →
        (pair x z ∈ D ↔ pair y w ∈ H) ∧
        match m with
        | .forest => ∀ n ∈ O, Steps N D n x z ↔ Steps N H n y w
        | _ => z = z

def Family (m : Arrow) (N O L J F : ZFSet.{u}) : Prop :=
  (∀ e ∈ F, ∃ j ∈ J, ∃ H ∈ N, e = pair j H ∧ Legal m N O L L H) ∧
    ∀ j ∈ J, ∀ H ∈ N, ∀ K ∈ N, pair j H ∈ F → pair j K ∈ F → H = K

def RosterCovers (m : Arrow) (N O L J : ZFSet.{u}) : Prop :=
  ∃ F ∈ N, Family m N O L J F ∧
    ∀ D ∈ N, Legal m N O L L D →
      ∃ j ∈ J, ∃ H ∈ N, pair j H ∈ F ∧ ∃ E ∈ N, MapTest m N O L D L H E

namespace Lang
local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies
local infix:20 " ⟺ₘ " => equiv

def matching (r : Tm) : Fm :=
  A fun x => A fun y => A fun z => A fun w =>
    pack x y ∊ₘ r ⟹ₘ pack z w ∊ₘ r ⟹ₘ (x ≐ₘ z ⟺ₘ y ≐ₘ w)

def into (s t : Tm) : Fm :=
  E fun r => matching r ∧ₘ Ab s fun x => Eb t fun y => pack x y ∊ₘ r

def shape (v d : Tm) : Fm :=
  (Ab d fun p => Eb v fun x => Eb v fun y => p ≐ₘ pack x y) ∧ₘ
  Ab v fun x => Ab v fun y => pack x y ∊ₘ d ⟹ₘ negation (x ≐ₘ y) ∧ₘ pack y x ∊ₘ d

def cap (l v d : Tm) : Fm :=
  Ab v fun x => Eb l fun a => E fun r => matching r ∧ₘ
    Ab v fun z => pack x z ∊ₘ d ⟹ₘ Eb a fun i => pack z i ∊ₘ r

def leaves (o v d : Tm) : Fm :=
  A fun s => (Ab s fun x => x ∊ₘ v) ⟹ₘ (Eb o fun n => into s n) ⟹ₘ
    (Eb s fun x => x ≐ₘ x) ⟹ₘ Eb s fun x => Ab s fun y => Ab s fun z =>
      pack x y ∊ₘ d ⟹ₘ pack x z ∊ₘ d ⟹ₘ y ≐ₘ z

def legal (m : Arrow) (o l v d : Tm) : Fm :=
  shape v d ∧ₘ cap l v d ∧ₘ
    match m with
    | .forest => leaves o v d
    | _ => d ≐ₘ d

def steps (d n x y : Tm) : Fm :=
  E fun w => (Eb n fun i => pack i y ∊ₘ w) ∧ₘ A fun i => A fun z =>
    pack i z ∊ₘ w ⟹ₘ z ≐ₘ x ∨ₘ Eb i fun j => E fun t =>
      pack j t ∊ₘ w ∧ₘ pack t z ∊ₘ d

def back (v d x t h y : Tm) : Fm :=
  E fun r => matching r ∧ₘ Ab t fun w => pack y w ∊ₘ h ⟹ₘ
    Eb v fun z => pack x z ∊ₘ d ∧ₘ pack w z ∊ₘ r

def mapTest (m : Arrow) (o v d t h f : Tm) : Fm :=
  matching f ∧ₘ (Ab v fun x => Eb t fun y => pack x y ∊ₘ f) ∧ₘ
    Ab v fun x => Ab t fun y => pack x y ∊ₘ f ⟹ₘ
      (match m with
       | .ordinary => x ≐ₘ x
       | _ => back v d x t h y) ∧ₘ
      Ab v fun z => Ab t fun w => pack z w ∊ₘ f ⟹ₘ
        (pack x z ∊ₘ d ⟺ₘ pack y w ∊ₘ h) ∧ₘ
        match m with
        | .forest => Ab o fun n => steps d n x z ⟺ₘ steps h n y w
        | _ => z ≐ₘ z

def family (m : Arrow) (o l j f : Tm) : Fm :=
  (Ab f fun p => Eb j fun i => E fun h => p ≐ₘ pack i h ∧ₘ legal m o l l h) ∧ₘ
    Ab j fun i => A fun h => A fun k => pack i h ∊ₘ f ⟹ₘ pack i k ∊ₘ f ⟹ₘ h ≐ₘ k

def roster (m : Arrow) (o l j : Tm) : Fm :=
  E fun f => family m o l j f ∧ₘ A fun d => legal m o l l d ⟹ₘ
    Eb j fun i => E fun h => pack i h ∊ₘ f ∧ₘ E fun e => mapTest m o l d l h e

def sentence (m : Arrow) : Formula := roster m (bound 2) (bound 1) (bound 0) 3

theorem inScope (m : Arrow) : (sentence m).Scoped 3 := by cases m <;> rfl

theorem eval (m : Arrow) (N O L J : ZFSet.{u}) :
    (sentence m).eval N [O,L,J] ↔ RosterCovers m N O L J := by cases m <;> rfl

theorem realizes (m : Arrow) {N O L J : ZFSet.{u}} (fr : Frame N) (ho : O ∈ N) (hl : L ∈ N)
    (hj : J ∈ N) : (sentence m).Realize N [O,L,J] ↔ RosterCovers m N O L J :=
  (interpret fr _ (extend (extend (extend (by simp [Valid]) hj) hl) ho) _ (inScope m)).trans
    (eval m N O L J)

variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  (hM : ModelsGround S.M) (hG : Generic S.forcing G)
include hM
theorem atNames (m : Arrow) (o l j : Stage.Domain hG) :
    Stage.sat hG [o,l,j] (sentence m) ↔ RosterCovers m (extension S.forcing G)
      (Stage.read hG o) (Stage.read hG l) (Stage.read hG j) :=
  (atFilter hM hG [o,l,j] _ (inScope m)).trans (eval m _ _ _ _)

theorem atCodes (m : Arrow) {O L J : ZFSet.{u}}
    (ho : O ∈ extension S.forcing G) (hl : L ∈ extension S.forcing G)
    (hj : J ∈ extension S.forcing G) :
    RosterCovers m (extension S.forcing G) O L J ↔
    ∃ o l j : Stage.Domain hG, Stage.read hG o = O ∧ Stage.read hG l = L ∧
      Stage.read hG j = J ∧ Stage.sat hG [o,l,j] (sentence m) := by
  constructor
  · intro c
    obtain ⟨o,rfl⟩ := Stage.read_surj hM hG ho
    obtain ⟨l,rfl⟩ := Stage.read_surj hM hG hl
    obtain ⟨j,rfl⟩ := Stage.read_surj hM hG hj
    exact ⟨o,l,j,rfl,rfl,rfl,(atNames hM hG m o l j).mpr c⟩
  · rintro ⟨o,l,j,rfl,rfl,rfl,h⟩
    exact (atNames hM hG m o l j).mp h

end Lang
end IU1712.Code
end
