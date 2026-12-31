import Directed.Transport
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {r₁ x₁ : Γ → Fn M}

theorem pastD (a : FnV A r₁) (b : FnV A x₁) (t : Num A p) :
    Num A (fun z => past (r₁ z) (x₁ z) (p z)) :=
  t.tab (r:=fun z i => cp (r₁ z i) (x₁ z i)) (Num.cp a b)

theorem translateD (g : Arithmetic M) (B : Real M) (a : FnV A r₁) (b : FnV A x₁) :
    FnV A (fun z => translate g B (r₁ z) (x₁ z)) :=
  let t := Num.norm (V.last A)
  (FnV.fixed (tables g B).productPC.1).call (t.cp ((pastD a.up b.up t).cp (Num.cp a b)))

def turn (g : Arithmetic M) (r : Fn M) (i : N M) (x : Fn M) (k : N M) :=
  turnAt g.project k (past r r k) i (x k)

theorem turnD (g : Arithmetic M) (i : N M) (a : FnV A r₁) (b : FnV A x₁) :
    FnV A (fun z => turn g (r₁ z) i (x₁ z)) := by
  let t := Num.norm (V.last A)
  have h : Inside (react g.project) := (tables g (tape (Null M))).turnPC.1
  have d := (FnV.fixed h).call (t.cp ((pastD a.up a.up t).cp ((Num.const i).cp b)))
  simp only [react_at] at d
  exact d

theorem turn_inside (a : Inside r₀) (b : Inside x₀) (g : Arithmetic M) (i : N M) :
    Inside (turn g r₀ i x₀) :=
  graph_exists ((turnD g i (FnV.fixed a) (FnV.fixed b)).call (Num.norm (V.root M)))

theorem turn_eq (a : Inside r₀) (g : Arithmetic M) (i : N M) (x : Fn M) :
    turn g r₀ i x = spin (name g.project r₀) i x :=
  funext fun k => (turnAt_spin g.projectPC a a i k x).symm

theorem turn_bound (g : Arithmetic M) (r x : Fn M) (i k : N M) (l : x k < g.size k) :
    turn g r i x k < g.size k := by
  unfold turn turnAt
  split
  · exact l
  next h =>
    obtain ⟨y,p⟩ := g.even k h
    rw [p]
    exact twist_range _ (p ▸ l)

theorem turn_step (a : Inside r₀) (b : Inside u) (g : Arithmetic M) (i : N M)
    (p : SamePrefix k r₀ u) (x y : Fn M) :
    turn g r₀ i x k = turn g u i y k ↔ x k = y k := by
  rw [turn,turn,past_same a a b b p p]
  constructor
  · intro h
    have d := congrArg (turnAt g.project k (past u u k) i) h
    rwa [turnAt_cancel,turnAt_cancel] at d
  intro h
  rw [h]

theorem turn_prefix (a : Inside r₀) (b : Inside u) (g : Arithmetic M) (i : N M)
    (p : SamePrefix k r₀ u) (x : Fn M) :
    SamePrefix k (turn g r₀ i x) (turn g u i x) :=
  fun _ l => (turn_step a b g i (shorter p (.inr l)) x x).mpr rfl

theorem left_transport (a : Inside r₀) (g : Arithmetic M) (i : N M) :
    Transport g (turn g r₀ i) :=
  ⟨fun v => turnD g i (FnV.fixed a) v,fun x k _ => turn_bound g r₀ x i k,
    fun x y _ _ _ _ _ _ => turn_step a a g i (fun _ _ => rfl) x y⟩

end Product

end Directed
