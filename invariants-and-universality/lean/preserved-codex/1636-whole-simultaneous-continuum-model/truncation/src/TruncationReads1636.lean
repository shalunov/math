import TruncationUniform1636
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
namespace Truncation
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
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open Residue (multiples)
open Summands (Compatible)
variable {q' : Cosets.Quot (multiples G (n'*n')) H} {b : Point H}
variable {B' : Sparse.Sum G I} {M' : Matrix I I G G D}
variable {P₀ : Presentation V I} {P₄ : Presentation V D.carrier}
variable {F' : Sparse.Sum D I} {O' : Fold.Operator F'}

variable {M : Matrix (Tag V) (Tag V) G G D}
    {B : Sparse.Sum G (Tag V)} {F : Sparse.Sum D (Tag V)}

theorem read (m : Palette.Universal M) (B : Sparse.Sum G (Tag V)) (O : Fold.Operator F)
    (h : V.AtMost I (V.power V.omega)) (S : Sparse.Sum G I) (v : Bilinear S.H S.H D)
    (z : Quiet n' v) :
    ∃ p : Arrow S.H B.H, ∀ x y, ((forms M B O).val n').val (p.val x) (p.val y) = v.val x y := by
  obtain ⟨f,l,i,t⟩ := m I h (Palette.slice S S v)
  obtain ⟨q,_,e⟩ := Palette.relabel S B l i
  refine ⟨q,Palette.same S S (Palette.pull (B':=S) (C':=S) ((forms M B O).val n') q q) v ?_⟩
  intro i a j b x y
  have r : Safe M n' (V.ev f i) (V.ev f j) := by
    intro u w g k
    rw [t _ a _ b]
    exact z _ _
      (((S.axis i).pow u n').symm.trans ((congrArg (S.axis i).val g).trans (S.axis i).one))
      (((S.axis j).pow w n').symm.trans ((congrArg (S.axis j).val k).trans (S.axis j).one))
  change ((matrix M n').tensor B B O O).val (q.val _) (q.val _) = _
  rw [e _ a,e _ b,Matrix.entry _ _ _ _ _ (ev_mem l a) (ev_mem l b)]
  change clip M n' _ _ _ _ = _
  rw [clip,ite_eq_left r,t _ a _ b]
  rfl

def Reads (p : Forms G D) :=
  ∀ n : V.N, ∀ L K : GroupCode V, Abelian L → Abelian K →
    V.AtMost L.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    Summands.Bounded L → Summands.Bounded K → ∀ v : Bilinear L K D, Quiet n v →
      ∃ (q : Arrow L G) (r : Arrow K G), ∀ x y, (p.val n).val (q.val x) (r.val y) = v.val x y

theorem reads (A : Summands.Alphabet V) {M : Matrix (Tag V) (Tag V) A.L A.L D}
    (m : Palette.Universal M) (B : Sparse.Sum A.L (Tag V)) (O : Fold.Operator F) :
    Reads (forms M B O) := by
  intro n L K a b u v h k w t
  obtain ⟨S⟩ := direct_sum A.comm (V.power V.omega)
  obtain ⟨p⟩ := Summands.retract A S a h u
  obtain ⟨q⟩ := Summands.retract A S b k v
  obtain ⟨f,c⟩ := read m B O (V.refl_bound _) S (pull w p.get q.get) (quiet _ _ t)
  refine ⟨Summands.compose p.put f,Summands.compose q.put f,?_⟩
  intro x y
  have e := c (p.put.val x) (q.put.val y)
  change _ = w.val (p.get.val (p.put.val x)) (q.get.val (q.put.val y)) at e
  rw [p.back,q.back] at e
  exact e

end Truncation
end Interval
end IU1636.Relative
