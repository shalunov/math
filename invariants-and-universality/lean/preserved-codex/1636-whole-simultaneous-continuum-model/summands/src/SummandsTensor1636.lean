import SummandsRetract1636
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
namespace Summands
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
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}

def Universal (w : Bilinear G G D') :=
  ∀ H K : GroupCode V, Abelian H → Abelian K → Bounded H → Bounded K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    ∀ v : Bilinear H K D', Palette.Factors v w

variable {P₃ : Presentation V D'.carrier}
theorem host (d : Displays V) (a : Abelian D') (l : Law P₃) :
    ∃ (G : GroupCode V) (P : Presentation V G.carrier) (w : Bilinear G G D'),
      Abelian G ∧ Law P ∧ w.Borel P P P₃ ∧ Universal w := by
  obtain ⟨A⟩ := alphabet V
  obtain ⟨P⟩ := Palette.present A.count A.L.unit_mem
  obtain ⟨M,h₁,h₂⟩ := Palette.universal d P P A.count A.count l
  obtain ⟨B,R,_,b,j,_⟩ := standard_sum (Charts.tags V) A.comm (Palette.law A.count P)
  obtain ⟨w,u,e⟩ := M.interpolate B B b b a l h₁
  refine ⟨_,R,w,B.abelian,j,u,?_⟩
  intro H K h k p q v t z
  obtain ⟨S⟩ := direct_sum A.comm (V.power V.omega)
  obtain ⟨r⟩ := retract A S h p v
  obtain ⟨s⟩ := retract A S k q t
  obtain ⟨f,g,i,o,c⟩ := Palette.complete B B h₂ w e _ (V.refl_bound _) S S
    (Palette.pull (B':=S) (C':=S) z r.get s.get)
  refine ⟨compose r.put f,compose s.put g,i.comp r.injective,o.comp s.injective,?_⟩
  intro x y
  have l' := c (r.put.val x) (s.put.val y)
  change _ = z.val (r.get.val (r.put.val x)) (s.get.val (s.put.val y)) at l'
  rw [r.back,s.back] at l'
  exact l'

end Summands
end Interval
end IU1636.Relative
