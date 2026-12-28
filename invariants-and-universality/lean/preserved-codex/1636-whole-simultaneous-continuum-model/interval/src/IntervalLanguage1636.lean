import IntervalCounting1636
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

namespace Equations
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v P' : V.obj}

/-- Instructions in a finite computation over a constant and binary symbols K.
Unary symbols can use the first input only. Unused slots are allowed. -/
def Cmd (V : ZFCModel.{0}) (K i c : V.obj) :=
  c = V.empty ∨ (∃ j, V.mem j V.omega ∧ c = V.ordered V.empty j) ∨
    ∃ l a b, V.mem l K ∧ V.mem a i ∧ V.mem b i ∧
      c = V.ordered V.one (V.ordered l (V.ordered a b))

def Valid (V : ZFCModel.{0}) (K n p : V.obj) :=
  V.mem n V.omega ∧ (∃ S, V.Map p n S) ∧ ∀ i, V.mem i n → Cmd V K i (V.ev p i)

def Step (V : ZFCModel.{0}) (K o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) (v r i c y : V.obj) :=
  (c = V.empty ∧ y = o) ∨
  (∃ j, V.mem j V.omega ∧ c = V.ordered V.empty j ∧ y = V.ev v j) ∨
    ∃ l a b, V.mem l K ∧ V.mem a i ∧ V.mem b i ∧
      c = V.ordered V.one (V.ordered l (V.ordered a b)) ∧
      y = μ l (V.ev r a) (V.ev r b)

def Reads (V : ZFCModel.{0}) (K X o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) (v r n p : V.obj) :=
  V.Map r n X ∧ ∀ i, V.mem i n → Step V K o μ v r i (V.ev p i) (V.ev r i)

def Satisfies (V : ZFCModel.{0}) (K E X o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) :=
  ∀ n p i j, V.mem (datum V n p i j) E → Valid V K n p → V.mem i n → V.mem j n →
    ∀ v r, V.Map v V.omega X → Reads V K X o μ v r n p → V.ev r i = V.ev r j

def Ternary (V : ZFCModel.{0}) (μ : V.obj → V.obj → V.obj → V.obj) :=
  ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {a b c}, DF 𝒞 a → DF 𝒞 b → DF 𝒞 c →
    DF 𝒞 (fun z => μ (a z) (b z) (c z))

def Closed (V : ZFCModel.{0}) (K X : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) :=
  ∀ l, V.mem l K → OnSet V X (μ l)

theorem realizable (b : Closed V K X μ) (z : V.mem o X) (h : V.Map v V.omega X)
    (t : V.Map r i X) (u : Cmd V K i d) : ∃ y, V.mem y X ∧ Step V K o μ v r i d y := by
  rcases u with e|⟨j,m,e⟩|⟨l,a,c,k,f,g,e⟩
  · exact ⟨o,z,.inl ⟨e,rfl⟩⟩
  · exact ⟨_,ev_mem h m,.inr (.inl ⟨_,m,e,rfl⟩)⟩
  exact ⟨_,b _ k (ev_mem t f) (ev_mem t g),.inr (.inr ⟨_,_,_,k,f,g,e,rfl⟩)⟩

theorem step_same (h : Step V K o μ v r i d y) (l : ∀ j, V.mem j i → V.ev r j = V.ev w j) :
    Step V K o μ v w i d y := by
  rcases h with a|a|⟨k,p,q,u,f,g,t,e⟩
  · exact .inl a
  · exact .inr (.inl a)
  exact .inr (.inr ⟨k,p,q,u,f,g,t,by rw [←l _ f,←l _ g,e]⟩)

end Equations
end Interval
end IU1636.Relative
