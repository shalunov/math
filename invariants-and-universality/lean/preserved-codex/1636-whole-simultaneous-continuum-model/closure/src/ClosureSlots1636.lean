import ClosureLayer1636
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
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
variable {C : Cube G V.omega} {i' j' : V.N}

structure Slots (V : ZFCModel.{0}) where
  op : V.N → V.N → V.N
  key : V.N → V.N
  sub : V.N → V.N
  code : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i j : 𝒳 → V.N}, DN 𝒞 i → DN 𝒞 j →
    DN 𝒞 (fun t => op (i t) (j t))
  keyD : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N}, DN 𝒞 i → DN 𝒞 (fun t => key (i t))
  subD : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N}, DN 𝒞 i → DN 𝒞 (fun t => sub (i t))
  first : ∀ i j, key (op i j) = i
  second : ∀ i j, sub (op i j) = j

theorem slots (V : ZFCModel.{0}) : Nonempty (Slots V) := by
  have b := cross_spec V V.omega V.omega
  obtain ⟨f,u,m,h⟩ := IU1634.Native.Palette.inverse
    (product_low b (omegaInf V) (V.refl_bound _) (V.refl_bound _))
  let op (i j : V.N) := N.read V (V.ev f (V.ordered i.val j.val))
  have l (i j : V.N) : V.ev u (op i j).val = V.ordered i.val j.val := by
    have a := pair_of b i.nat j.nat
    have e : op i j = ⟨_,ev_mem m a⟩ := N.read_val (M:=V) ⟨_,ev_mem m a⟩
    rw [e]
    exact h _ a
  refine ⟨⟨op,fun i => topN V (V.ev u i.val),fun i => lowN V (V.ev u i.val),
    fun i j => DN.read ((DF.const _ f).ev (DF.ordered i j)),
    fun i => topD ((DF.const _ u).ev i),fun i => lowD ((DF.const _ u).ev i),?_,?_⟩⟩
  · intro i j
    rw [l,topN,π₀_pair,N.read_val]
  intro i j
  rw [l,lowN,π₁_pair,N.read_val]

theorem ext {x y : Point C.H} (e : ∀ n, atN C x n = atN C y n) : x=y :=
  C.ext (fun _ h => e ⟨_,h⟩)

end Closure
end Interval
end IU1636.Relative
