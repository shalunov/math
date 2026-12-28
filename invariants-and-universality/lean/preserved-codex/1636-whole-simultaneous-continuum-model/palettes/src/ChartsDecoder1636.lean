import ChartsLabels1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Charts
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}

open BorelHosts (Cantor)

def Measurable (P' : Presentation V X) (Q' : Presentation V Y) (R' : Presentation V U)
    (δ : V.obj → V.obj → V.obj) :=
  ∀ {Z A} {α β : V.obj → V.obj}, Family V Z A → P'.Plot Z A α → Q'.Plot Z A β →
    R'.Plot Z A (fun t => δ (α t) (β t))

structure Decoder (P' : Presentation V X) (δ : V.obj → V.obj → V.obj) : Prop where
  df : Binary V δ
  typed : ∀ x y, V.mem x (Tag V) → V.mem y (Tag V) → V.mem (δ x y) X
  measurable : Measurable (tags V) (tags V) P' δ
  read : ∀ J, V.AtMost J (Cantor V) → ∀ γ : V.obj → V.obj → V.obj,
    Binary V γ → (∀ i j, V.mem i J → V.mem j J → V.mem (γ i j) X) →
    ∃ r, V.Map r J (Tag V) ∧ V.InjOn r J ∧
      ∀ i j, V.mem i J → V.mem j J → δ (V.ev r i) (V.ev r j) = γ i j

theorem universal (sq : Square V W D) (P' : Presentation V X) (B' : Readout P') :
    Decoder P' (fun x y => B'.get (eval V D x y)) := by
  refine ⟨fun x y => B'.out (evalD V D x y),
    fun _ _ a b => B'.typed _ (sq.value a b),fun a b c => B'.measurable a (sq.plot a b c),?_⟩
  intro J a γ v h
  obtain ⟨I,U,m,w⟩ := Palette.inverse a
  let c (p) := B'.pack (γ (V.ev U (π₀ V p)) (V.ev U (π₁ V p)))
  obtain ⟨H,g,t⟩ := V.func W (Cantor V) c
    (B'.source (v ((DF.const _ U).ev (fieldDF V false (DF.input _)))
      ((DF.const _ U).ev (fieldDF V true (DF.input _))))) (fun _ _ => B'.input _)
  obtain ⟨L,R,l,r,k⟩ := sq.univ.2 H g
  let code := fun i => V.ordered (V.ev I i) (V.ordered (V.ev L (V.ev I i)) (V.ev R (V.ev I i)))
  obtain ⟨p,n,e⟩ := V.func J (Tag V) code (by unfold code;cells1634)
    (fun _ x => pair_mem (ev_mem m x) (pair_mem (ev_mem l (ev_mem m x)) (ev_mem r (ev_mem m x))))
  refine ⟨p,n,?_,?_⟩
  · intro x y hx hy eq
    rw [←ev_map n hx,←ev_map n hy,e _ hx,e _ hy] at eq
    have z := (ordered_inj (M:=V) eq).1
    exact (w _ hx).symm.trans ((congrArg (V.ev U) z).trans (w _ hy))
  intro x y hx hy
  have u := ev_mem m hx
  have s := ev_mem m hy
  have b := pair_of sq.prod u s
  have z := pair_of sq.prod (ev_mem l u) (ev_mem r s)
  simp only [e _ hx,e _ hy,eval,code,left,right,π₁_pair,π₀_pair]
  rw [ev_map sq.univ.1 z,ev_map l u,ev_map r s,←k _ _ u s,←ev_map g b,t _ b]
  simp only [c,π₀_pair,π₁_pair,w _ hx,w _ hy,B'.left _ (h _ _ hx hy)]

theorem decoder (d : Displays V) (P' : Presentation V X) :
    ∃ δ, Decoder P' δ := by
  obtain ⟨W,D,b,s,h⟩ := d
  obtain ⟨B⟩ := readout P'
  exact ⟨_,universal ⟨b,s,h⟩ P' B⟩
end Charts
end Interval
end IU1636.Relative
