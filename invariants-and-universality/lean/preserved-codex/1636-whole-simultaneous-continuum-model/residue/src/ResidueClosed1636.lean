import ResidueUniversal1636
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
namespace Residue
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
variable {B' : Box G} {E' : Box D} {R : Presentation V D.carrier}
variable {w : Bilinear G G D} {V₁ V₂ : GroupCode V} {W : Bilinear V₁ V₂ E'.H}

/-- The input sum is chosen before the output. This is needed when we
use the same group as an output in another tensor. -/
theorem sum (d : Displays V) (A : Summands.Alphabet V)
    (P : Presentation V A.L.carrier) (B : Sparse.Sum A.L (Tag V))
    {Q : Presentation V B.H.carrier} (b : Layout (Charts.tags V) P A.L.id Q)
    (a : Abelian D) (l : Law R) :
    ∃ w : Bilinear B.H B.H D, w.Borel Q Q R ∧ Represents w := by
  obtain ⟨M,h₁,h₂⟩ := Palette.universal d P P A.count A.count l
  obtain ⟨w,u,e⟩ := M.interpolate B B b b a l h₁
  refine ⟨w,u,channel ?_⟩
  intro H K h k p q v t z
  obtain ⟨S⟩ := direct_sum A.comm (V.power V.omega)
  obtain ⟨r⟩ := Summands.retract A S h p v
  obtain ⟨s⟩ := Summands.retract A S k q t
  obtain ⟨f,g,i,o,c⟩ := Palette.complete B B h₂ w e _ (V.refl_bound _) S S
    (Palette.pull (B':=S) (C':=S) z r.get s.get)
  refine ⟨Summands.compose r.put f,Summands.compose s.put g,i.comp r.injective,o.comp s.injective,?_⟩
  intro x y
  have l' := c (r.put.val x) (s.put.val y)
  change _ = z.val (r.get.val (r.put.val x)) (s.get.val (s.put.val y)) at l'
  rw [r.back,s.back] at l'
  exact l'

theorem closed (d : Displays V) :
    ∃ (G : GroupCode V) (P : Presentation V G.carrier) (w : Bilinear G G G),
      Abelian G ∧ Separated G ∧ Law P ∧ w.Borel P P P ∧ Complete w ∧
      ∀ (D : GroupCode V) (R : Presentation V D.carrier) (k : Law R) (E : Box D), Abelian D →
        ∃ v : Bilinear G G E.H, v.Borel P P (E.chart k) ∧ Complete v := by
  obtain ⟨A⟩ := Summands.alphabet V
  obtain ⟨P⟩ := Palette.present A.count A.L.unit_mem
  obtain ⟨B,Q,_,b,l,_⟩ := standard_sum (Charts.tags V) A.comm (Palette.law A.count P)
  obtain ⟨C⟩ := box B.abelian
  obtain ⟨u,e,t⟩ := sum d A P B b B.abelian l
  refine ⟨C.H,C.chart l,tensor C C u,C.swap,C.separated,C.law l,borel C C u l l e,
    complete C C t,?_⟩
  intro D R k E a
  obtain ⟨v,h,y⟩ := sum d A P B b a k
  exact ⟨_,borel C E v l k h,complete C E y⟩

end Residue
end Interval
end IU1636.Relative
