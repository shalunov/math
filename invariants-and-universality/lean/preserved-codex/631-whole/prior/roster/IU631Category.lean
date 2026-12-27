import IU631Domain
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

theorem allR {p : Γ → Real M → Prop}
    (h : D A.up (fun t => p t.1 (view M t.2))) : D A (fun t => ∀ x, p t x) :=
  (D.exR (r:=fun t x => ¬ p t x) h.neg).neg.congr fun _ =>
    ⟨fun u x => Classical.byContradiction fun n => u ⟨x,n⟩,fun u ⟨x,n⟩ => n (u x)⟩

/-- Only the occupied slots enter the cylinders. In particular a repeated
position makes no new topological factor. -/
def Agree (p n : N M) (x y : Real M) :=
  ∀ s, Used p s → ∀ i : N M, i < n →
    (M.mem (cp s i).v x.v ↔ M.mem (cp s i).v y.v)

def Test (T : M.obj) (j : N M) (x : Real M) := M.mem (M.ordered j.v x.v) T

def Schedule (p : N M) (T : M.obj) :=
  (∀ j x, Test T j x → ∃ n, ∀ y, Agree p n x y → Test T j y) ∧
  (∀ j x n, ∃ y, Agree p n x y ∧ Test T j y)

def Pass (T : M.obj) (x : Real M) := ∀ j, Test T j x
def Small (p : N M) (P : Real M → Prop) :=
  ∃ T, Schedule p T ∧ ∀ x, P x → ¬ Pass T x
def Coded (P : Real M → Prop) := D (base M) (fun a => P (view M a))

theorem agreeD (hi : Num A i) (hj : Num A j) (hx : RV A x) (hy : RV A y) :
    D A (fun a => Agree (i a) (j a) (x a) (y a)) := by
  unfold Agree
  repeat' first | with_reducible apply usedD | roster1
  · exact hx.up.up
  · exact hy.up.up

theorem testD (ha : V A a) (hj : Num A j) (hx : RV A x) :
    D A (fun t => Test (a t) (j t) (x t)) := (hj.v.ord hx.v).mem ha

syntax "cat1" : tactic
macro_rules
  | `(tactic| cat1) => `(tactic| first
    | with_reducible apply allR | with_reducible apply testD
    | with_reducible apply agreeD | with_reducible apply chartD
    | with_reducible apply usedD | with_reducible apply fiberD
    | roster1)

theorem scheduleD (hi : Num A i) (ha : V A a) :
    D A (fun t => Schedule (i t) (a t)) := by
  unfold Schedule
  repeat' cat1

theorem passD (ha : V A a) (hx : RV A x) :
    D A (fun t => Pass (a t) (x t)) := by
  apply D.allN
  exact testD ha.up (Num.norm (V.last _)) hx.up

theorem codedSet {P : Real M → Prop} (h : Coded P) :
    ∃ X, ∀ y, M.mem y X ↔ ∃ x : Real M, y = x.v ∧ P x := by
  obtain ⟨X,hX⟩ := sep (M.power M.omega) h
  refine ⟨X,fun y => (hX y).trans ?_⟩
  constructor
  · rintro ⟨hy,hp⟩
    let r : Real M := ⟨y,(M.power_spec _ _).mp hy⟩
    exact ⟨r,rfl,(show view M y = r from view_eq r) ▸ hp⟩
  · rintro ⟨x,rfl,hx⟩
    exact ⟨(M.power_spec _ _).mpr x.sub,by rwa [view_eq]⟩

theorem shrink {p : N M} {P Q : Real M → Prop} (h : Small p P)
    (e : ∀ x, Q x → P x) : Small p Q := by
  obtain ⟨T,d,h⟩ := h
  exact ⟨T,d,fun x t => h x (e x t)⟩

def Heavy (M : Model.{u}) (κ B W : M.obj) (z : Real M) (p : N M) (a c d : M.obj) :=
  Fits M κ B p a c d ∧ ¬ Small p (Fiber M κ B W p a c d z)

theorem heavyD {κ B W : Γ → M.obj}
    (hκ : V A κ) (hb : V A B) (hw : V A W) (hz : RV A z)
    (hi : Num A i) (ha : V A a) (hc : V A c) (hd : V A d) :
    D A (fun t => Heavy M (κ t) (B t) (W t) (z t) (i t) (a t) (c t) (d t)) := by
  apply (fitsD hκ hb hi ha hc hd).and
  unfold Small
  apply D.neg
  apply D.ex
  apply (scheduleD hi.up (V.last _)).and
  apply allR
  exact (fiberD hκ.up.up hb.up.up hw.up.up hi.up.up ha.up.up hc.up.up hd.up.up
    hz.up.up (RV.view (V.last _))).imp
      (passD (V.last _).up (RV.view (V.last _))).neg

def Common (M : Model.{u}) (κ B W : M.obj) (p : N M) (z x : Real M) :=
  ∃ a c d, Fiber M κ B W p a c d z x

theorem commonD {κ B W : Γ → M.obj}
    (hκ : V A κ) (hb : V A B) (hw : V A W) (hi : Num A i) (hz : RV A z) (hx : RV A x) :
    D A (fun t => Common M (κ t) (B t) (W t) (i t) (z t) (x t)) := by
  unfold Common
  apply D.ex
  apply D.ex
  apply D.ex
  exact fiberD hκ.up.up.up hb.up.up.up hw.up.up.up hi.up.up.up
    (V.last _).up.up (V.last _).up (V.last _) hz.up.up.up hx.up.up.up

end IU631FO
