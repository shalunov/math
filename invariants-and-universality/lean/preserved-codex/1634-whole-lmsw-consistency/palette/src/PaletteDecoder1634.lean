import CanvasBase1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}

theorem inverse (s : V.AtMost A B) :
    ∃ I J, V.Map I A B ∧ ∀ x, V.mem x A → V.ev J (V.ev I x) = x := by
  obtain ⟨I,m,j⟩ := s
  obtain ⟨J,u⟩ := V.defineRel B A (fun y x => V.atPair I x y) (by slots1634)
  refine ⟨I,J,m,?_⟩
  intro x hx
  have b := (m.2 _ hx).1
  have t : V.uniqueAt J (V.app I x) x := by
    refine ⟨(u.2 _ _ b hx).mpr (m.2 _ hx).2,?_⟩
    intro y h
    obtain ⟨_,_,_,k,w⟩ := u.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) w
    exact j _ _ k hx (map_at m ((u.2 _ _ b k).mp h))
  rw [ev_map m hx]
  have v := Exists.intro x t
  unfold IU16410.ZFCModel.ev
  rw [dite_eq_left v]
  exact t.2 _ v.choose_spec.1

abbrev val2 (V : ZFCModel.{0}) (f x y : V.obj) := V.ev f (V.ordered x y)

theorem pair_of (u : V.Product A B X) (a : V.mem x A) (b : V.mem y B) :
    V.mem (V.ordered x y) X := (u _).mpr ⟨_,_,a,b,rfl⟩

def Universal (V : ZFCModel.{0}) (B K F : V.obj) :=
  V.Map F B K ∧ ∀ f, V.Map f B K →
    ∃ l r, V.Map l V.omegaTwo V.omegaTwo ∧ V.Map r V.omegaTwo V.omegaTwo ∧
      ∀ x y, V.mem x V.omegaTwo → V.mem y V.omegaTwo →
        val2 V F (V.ev l x) (V.ev r y) = val2 V f x y

def Realized (V : ZFCModel.{0}) (B K : V.obj) (R : V.obj → V.obj → V.obj → Prop) :=
  ∀ f, V.Map f B K →
    ∃ l r, V.Map l V.omegaTwo V.omegaTwo ∧ V.Map r V.omegaTwo V.omegaTwo ∧
      ∀ x y, V.mem x V.omegaTwo → V.mem y V.omegaTwo → ∀ z, V.mem z K →
        (R (V.ev l x) (V.ev r y) z ↔ z = val2 V f x y)

theorem decoder (b : V.Product V.omegaTwo V.omegaTwo B) (o : V.mem V.empty K)
    {R : V.obj → V.obj → V.obj → Prop} (d : Internal3 V R) (a : Realized V B K R) :
    ∃ F, Universal V B K F := by
  obtain ⟨F,m,s⟩ := totalize (R:=fun t z => R (π₀ V t) (π₁ V t) z)
    (d (fieldDF V false (DF.here _).up) (fieldDF V true (DF.here _).up) (DF.here _)) B K o
  refine ⟨F,m,?_⟩
  intro f fm
  obtain ⟨l,r,u,v,g⟩ := a _ fm
  refine ⟨_,_,u,v,?_⟩
  intro x y hx hy
  have q := pair_of b (ev_mem u hx) (ev_mem v hy)
  have k := ev_mem fm (pair_of b hx hy)
  have h := g x y hx hy
  have j := s _ q ⟨_,k,by rw [π₀_pair,π₁_pair];exact (h _ k).mpr rfl⟩
  rw [π₀_pair,π₁_pair] at j
  exact (ev_map m q).trans ((h _ (m.2 _ q).1).mp j)
end Palette
end
end IU1634.Native
