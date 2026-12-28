import NilShort1636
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
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

variable {w₁ w₂ w₃ : Short V}

theorem Identity.symm (h : Identity V E w₁ w₂) : Identity V E w₂ w₁ :=
  fun _ _ _ m _ f => (h _ _ _ m _ f).symm

theorem Identity.trans (h : Identity V E w₁ w₂) (g : Identity V E w₂ w₃) : Identity V E w₁ w₃ :=
  fun _ _ _ m _ f => (h _ _ _ m _ f).trans (g _ _ _ m _ f)

def Trivial (V : ZFCModel.{0}) (E : V.obj) :=
  ∀ X o M, Object V E X o M → ∀ x, V.mem x X → x = o

def Flat (V : ZFCModel.{0}) (E : V.obj) :=
  ∀ X o M, Object V E X o M → ∀ x y, V.mem x X → V.mem y X → op V M x y = o

def Squares (V : ZFCModel.{0}) (E : V.obj) :=
  ∀ X o M, Object V E X o M → ∀ x, V.mem x X → op V M x x = o

def Comm (V : ZFCModel.{0}) (E : V.obj) :=
  ∀ X o M, Object V E X o M → ∀ x y, V.mem x X → V.mem y X → op V M x y = op V M y x

structure Respects (V : ZFCModel.{0}) (E X o M : V.obj) : Prop where
  nontrivial : ¬ Trivial V E
  flat : Flat V E → ∀ x y, V.mem x X → V.mem y X → op V M x y = o
  squares : Squares V E → ∀ x, V.mem x X → op V M x x = o
  comm : Comm V E → ∀ x y, V.mem x X → V.mem y X → op V M x y = op V M y x

theorem assigning (hx : V.mem x X) (hy : V.mem y X)
    (hi : V.mem i V.omega) (hj : V.mem j V.omega) (ne : i ≠ j) :
    ∃ f, V.Map f V.omega X ∧ V.ev f i = x ∧ V.ev f j = y := by
  obtain ⟨f,m,e⟩ := V.func V.omega X (fun a => if a = i then x else y)
    (branch (by cells1634) (DF.const _ _) (DF.const _ _)) (by intro _ _;split <;> assumption)
  exact ⟨f,m,by rw [e i hi,ite_eq_left rfl],by rw [e j hj,ite_eq_right ne.symm]⟩

theorem ident_letter_zero {hi : V.mem i V.omega} (h : Identity V E (.letter i hi) .zero) :
    Trivial V E := by
  intro X o M m x hx
  obtain ⟨f,g,e⟩ := V.func V.omega X (fun _ => x) (DF.const _ _) (fun _ _ => hx)
  exact (e i hi).symm.trans (h _ _ _ m f g)

theorem ident_letters {hi : V.mem i V.omega} {hj : V.mem j V.omega}
    (h : Identity V E (.letter i hi) (.letter j hj)) (ne : i ≠ j) : Trivial V E := by
  intro X o M m x hx
  obtain ⟨f,g,p,q⟩ := assigning hx m.zero.1 hi hj ne
  exact p.symm.trans ((h _ _ _ m f g).trans q)

theorem ident_letter_prod (a : Law V E) {hi : V.mem i V.omega}
    {hj : V.mem j V.omega} {hk : V.mem k V.omega}
    (h : Identity V E (.letter i hi) (.prod j k hj hk)) : Trivial V E := by
  intro X o M m x hx
  obtain ⟨f,g,e⟩ := V.func V.omega X (fun _ => x) (DF.const _ _) (fun _ _ => hx)
  have t := h _ _ _ m f g
  simp only [Short.eval,e _ hi,e _ hj,e _ hk] at t
  have z := a _ _ _ m hx hx hx
  rw [←t,←t] at z
  exact z

end Nil
end Interval
end IU1636.Relative
