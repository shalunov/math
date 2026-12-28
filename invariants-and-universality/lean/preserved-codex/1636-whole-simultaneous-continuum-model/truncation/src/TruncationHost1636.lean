import TruncationReads1636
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

theorem host (u : Displays V) (a : Abelian D) (l : Law P₄) :
    ∃ (G : GroupCode V) (Q : Presentation V G.carrier) (p : Forms G D),
      Abelian G ∧ Law Q ∧ Reads p ∧ ∀ n, (p.val n).Borel Q Q P₄ := by
  obtain ⟨A⟩ := Summands.alphabet V
  obtain ⟨P⟩ := Palette.present A.count A.L.unit_mem
  obtain ⟨M,h,t⟩ := Palette.universal u P P A.count A.count l
  obtain ⟨B,Q,_,b,k,_⟩ := standard_sum (Charts.tags V) A.comm (Palette.law A.count P)
  obtain ⟨F⟩ := direct_sum a (Tag V)
  obtain ⟨O⟩ := operator F a
  obtain ⟨S,s⟩ := layout (Charts.tags V) P₄ D.unit_mem F.carrier
  exact ⟨_,Q,forms M B O,B.abelian,k,reads A t B O,measurable M B O b s l h A.count⟩

theorem correct {p : Forms T' D} (h : Reads p) (d : Abelian D) (v : Divisible D)
    (a : Abelian G) (b : Abelian H)
    (l : V.AtMost G.carrier (V.power V.omega)) (m : V.AtMost H.carrier (V.power V.omega))
    (w : Bilinear G H D) (t : Quiet i' w) (e : 0 < n') :
    ∃ (q : Arrow G T') (r : Arrow H T'), ∀ x y, power x n' = 1 → power y n' = 1 →
      (p.val i').val (q.val x) (r.val y) = w.val x y := by
  obtain ⟨L,K,f,g,z,u,y,s,c,k,j,o,n⟩ := Truncation.step a b d v e w t
  obtain ⟨q,r,b⟩ := h i' L K u y (IU16410.ZFCModel.trans s l) (IU16410.ZFCModel.trans c m) k j z o
  exact ⟨Summands.compose f q,Summands.compose g r,fun x y h i => (b _ _).trans (n _ _ h i)⟩

end Truncation
end Interval
end IU1636.Relative
