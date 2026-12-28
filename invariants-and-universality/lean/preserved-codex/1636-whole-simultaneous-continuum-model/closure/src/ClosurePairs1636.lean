import ClosureInputs1636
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
namespace Closure
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Heisenberg (Twist null col both row)
open Summands (compose)
variable {X' Y' A' B' : GroupCode V} {R : Presentation V D.carrier}
variable {P₄ : Presentation V X'.carrier} {P₅ : Presentation V Y'.carrier}
variable {T : Twist (null G H)} {P₆ : Presentation V T.H.carrier}

theorem pair (j : Normalized.Product V G H P₁ P₂ T P₆)
    (s : Split P₄) (p : Renders P₄ P₁) (q : Renders P₄ P₂) : Renders P₄ P₆ := by
  obtain ⟨w,e,a⟩ := p
  obtain ⟨v,f,k⟩ := q
  let i := Truncation.pull w s.left s.left
  let r := Truncation.pull v s.right s.right
  let t : Bilinear X' X' T.H :=
    { val x y := T.pair (i.val x y) (r.val x y)
      df x y := T.pairD (i.df x y) (r.df x y)
      left := by
        intro x y z
        rw [i.left,r.left,T.product]
        exact congrArg (T.pair _) (mul_one _).symm
      right := by
        intro x y z
        rw [i.right,r.right,T.product]
        exact congrArg (T.pair _) (mul_one _).symm }
  refine ⟨t,fun u x y => j.merge u (e u (s.first u x) (s.first u y))
    (f u (s.second u x) (s.second u y)),?_⟩
  intro A B h g l m z
  obtain ⟨p,q,d⟩ := a A B h g l m (Residue.post z (row T))
  obtain ⟨x,y,o⟩ := k A B h g l m (Residue.post z (col T))
  obtain ⟨α,b⟩ := s.merge A p x
  obtain ⟨β,c⟩ := s.merge B q y
  refine ⟨α,β,fun x y => Heisenberg.projections T ?_ ?_⟩
  · simp only [t,i,Truncation.pull,Heisenberg.row_eq,(b x).1,(c y).1,d]
    rfl
  simp only [t,r,Truncation.pull,Heisenberg.col_eq,(b x).2,(c y).2,o]
  rfl

theorem attach (j : Normalized.Product V G H P₁ P₂ T P₆)
    (a : Expands P₁) (b : ∀ (X : GroupCode V) (P : Presentation V X.carrier), Split P →
      Supplies P P₁ → Supplies P P₂ → Renders P P₂) : Expands P₆ :=
  fun X P s h => pair j s (a X P s (h.trans (fst j)))
    (b X P s (h.trans (fst j)) (h.trans (snd j)))

end Closure
end Interval
end IU1636.Relative
