import IU863Count
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def Flat (m : N M) (F : Real M → Z M) := ∀ a b, Agree a b m → F a = F b
def MapR (M : Model.{u}) (T : Real M → Real M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃x : Γ → Real M⦄, RV A x → RV A (fun t => T (x t))

variable {F G : Real M → Z M} {a b : Real M}
theorem massSingle (d : ZR F) (v : Flat m F) (b : Real M) (p : ∀ a, ¬Agree a b m → F a = 0) :
    mass m F = F b := by
  obtain ⟨i,l,g⟩ := sample_exists m b
  unfold mass
  rw [sumSingle (d.array m) l (by
    intro j r t
    exact p _ (fun z => t (sample_inj r l (chain z (back g)))))]
  exact v _ _ g

theorem massPoint (d : ZR F) (v : Flat m F) (a : Real M) :
    mass m (fun b => oneAt (Agree b a m) (F b)) = F a := by
  have t : ZR (fun b => oneAt (Agree b a m) (F b)) :=
    fun _ _ _ x => oneD (agreeD x (RV.const _) (Num.const _)) (d x)
  have u : Flat m (fun b => oneAt (Agree b a m) (F b)) := by
    intro x y e; dsimp only
    rw [v _ _ e,show Agree x a m = Agree y a m from
      propext ⟨chain (back e),chain e⟩]
  rw [massSingle t u a (fun _ h => one_no h _),one_yes (show Agree a a m from fun _ _ => rfl)]

theorem massPerm {T : Real M → Real M} (d : MapR M T)
    (v : ∀ a, T (T a) = a) (w : ∀ a b, Agree a b m → Agree (T a) (T b) m)
    (e : ZR F) (t : Flat m F) : mass m (fun a => F (T a)) = mass m F := by
  let B := fun a b => oneAt (Agree b (T a) m) (F b)
  have z : ZRR B := fun _ _ _ _ u p => oneD (agreeD p (d u) (Num.const _)) (e p)
  rw [massEq m (G:=fun a => mass m (B a)) (fun a => (massPoint e t _).symm),
    massSwap z]
  apply massEq
  intro b
  have q (a) : Agree b (T a) m ↔ Agree a (T b) m := by
    constructor
    · intro g; have y := w _ _ (back g); rwa [v] at y
    intro g; have y := w _ _ (back g); rwa [v] at y
  rw [massEq m (G:=fun a => oneAt (Agree a (T b) m) (F b)) (by
    intro a; unfold B; rw [q])]
  exact massPoint (zrC _) (fun _ _ _ => rfl) _

theorem weightFlat {P : Real M → Prop} (t : Local m P) : Flat m (weight P) := by
  intro a b g
  unfold weight
  rw [show P a = P b from propext ⟨t _ _ g,t _ _ (back g)⟩]

def joint (m : N M) (F : Real M → Real M → Z M) :=
  mass m (fun b => mass m (fun a => F a b))

theorem jointPoint (m : N M) (z : Real M) (c : Z M) :
    joint m (fun a b => oneAt (Agree z (join a b) (ev m)) c) = c := by
  have eq (a b : Real M) : Agree z (join a b) (ev m) ↔
      Agree a (left z) m ∧ Agree b (right z) m := by
    constructor
    · intro e; have d := split_agree (back e)
      rwa [left_join,right_join] at d
    rintro ⟨g,h⟩; have q := back (join_agree g h)
    rwa [split_join] at q
  unfold joint
  rw [massEq m (G:=fun b => oneAt (Agree b (right z) m) c) (by
    intro b
    by_cases t : Agree b (right z) m
    · rw [one_yes t,massEq m (G:=fun a => oneAt (Agree a (left z) m) c) (by
        intro a; simp only [eq,t,and_true])]
      exact massPoint (zrC _) (fun _ _ _ => rfl) _
    rw [one_no t,massEq m (G:=fun _ => 0) (by
      intro a; exact one_no (fun u => t ((eq _ _).mp u).2) _),massC]
    grind)]
  exact massPoint (zrC _) (fun _ _ _ => rfl) _

theorem splitMass (d : ZR F) (v : Flat (ev m) F) :
    joint m (fun a b => F (join a b)) = mass (ev m) F := by
  let B := fun b a z => oneAt (Agree z (join a b) (ev m)) (F z)
  have t (b) : ZRR (B b) :=
    fun _ _ _ _ x y => oneD (agreeD y (x.join (RV.const _)) (Num.const _)) (d y)
  have w : ZRR (fun b z => mass m (fun a => B b a z)) := by
    intro Γ A x y a b
    apply massD (F:=fun i r => B (x i) r (y i))
    exact oneD (agreeD b.up ((sampleD _ (Num.norm (V.last _))).join a.up)
      (Num.const _)) (d b.up)
  unfold joint
  rw [massEq m (G:=fun b => mass m (fun a => mass (ev m) (B b a))) (fun b =>
    massEq m (fun a => (massPoint d v _).symm)),
    massEq m (G:=fun b => mass (ev m) (fun z => mass m (fun a => B b a z)))
      (fun b => massSwap (t b) _ _),massSwap w]
  exact massEq _ (fun z => jointPoint m z _)
end IU863.Labels.Walsh
end
