import LabelledAccepted1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}

open Palette (val2)
abbrev Tags (V : ZFCModel.{0}) := cross V V.omegaTwo (cross V V.omegaTwo V.omegaTwo)
theorem tags_low (V : ZFCModel.{0}) : V.AtMost (Tags V) V.omegaTwo :=
  cross_low (V.refl_bound _) (cross_low (V.refl_bound _) (V.refl_bound _))

def raw (V : ZFCModel.{0}) (F M x y : V.obj) := V.ev M (val2 V F (arg V x) (res V y))
theorem rawDF (V : ZFCModel.{0}) (F M : V.obj) : Binary V (raw V F M) :=
  fun x y => (DF.const _ _).ev ((DF.const _ _).ev ((argDF V x).ordered (resDF V y)))

structure Decoder (V : ZFCModel.{0}) (Y : V.obj) (δ : V.obj → V.obj → V.obj) : Prop where
  df : Binary V δ
  read : ∀ J, V.AtMost J V.omegaTwo → ∀ γ : V.obj → V.obj → V.obj,
    Binary V γ → (∀ i j, V.mem i J → V.mem j J → V.mem (γ i j) Y) →
    ∃ r, V.Map r J (Tags V) ∧ V.InjOn r J ∧
      ∀ i j, V.mem i J → V.mem j J → δ (V.ev r i) (V.ev r j) = γ i j

theorem decoder (s : V.Product V.omegaTwo V.omegaTwo B) (d : Palette.Universal V B V.omegaTwo F)
    (u : V.AtMost Y V.omegaTwo) : ∃ M, Decoder V Y (raw V F M) := by
  obtain ⟨M',M,b,c⟩ := Palette.inverse u
  refine ⟨M,rawDF V F M,?_⟩
  intro J a γ v h
  obtain ⟨I,m,k⟩ := a
  obtain ⟨g,q,t⟩ := totalize (R:=fun u v => ∃ x y, V.mem x J ∧ V.mem y J ∧
    u = V.ordered (V.ev I x) (V.ev I y) ∧ v = V.ev M' (γ x y))
    (by cells1634;apply v <;> cells1634) B V.omegaTwo (zero_two V)
  obtain ⟨L,R,l,r,w⟩ := d.2 g q
  let code := fun i => V.ordered (V.ev I i) (V.ordered (V.ev L (V.ev I i)) (V.ev R (V.ev I i)))
  obtain ⟨p,n,e⟩ := V.func J (Tags V) code (by unfold code;cells1634)
    (fun _ x => pair_mem (ev_mem m x) (pair_mem (ev_mem l (ev_mem m x)) (ev_mem r (ev_mem m x))))
  refine ⟨p,n,?_,?_⟩
  · intro x y hx hy eq
    rw [←ev_map n hx,←ev_map n hy,e _ hx,e _ hy] at eq
    exact ev_inj m k hx hy (ordered_inj (M:=V) eq).1
  intro x y hx hy
  have a := ev_mem m hx
  have z := ev_mem m hy
  have g := pair_of s a z
  obtain ⟨i,j,hi,hj,eq,f⟩ := t _ g ⟨_,ev_mem b (h _ _ hx hy),x,y,hx,hy,rfl,rfl⟩
  obtain ⟨i',j'⟩ := ordered_inj (M:=V) eq
  obtain rfl := ev_inj m k hx hi i'
  obtain rfl := ev_inj m k hy hj j'
  simp only [e _ hx,e _ hy,raw,code,arg,res,π₁_pair,π₀_pair]
  rw [
    w _ _ a z,val2,ev_map q g,f,c _ (h _ _ hx hy)]

end Labelled
end Interval
end IU1636.Relative
