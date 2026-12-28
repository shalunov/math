import SpreadScale1636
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
namespace Spread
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
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
variable {A₀ : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open Stitch (Late)
open TorsionPairs (killed killed_later)
open AdicTor (depth depthD enough later divides)
open AdicTor (Base)
open Rational (Dual)
open Resolution (Cover)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H}
open Resolution (Integers)
open Heisenberg (powers_measurable)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {Q : Cosets.Quot (Tor (G:=G)) H}

structure Fraction (L : Rational.Line V) where
  n : Point L.H → V.N
  i : Point L.H → V.N
  j : Point L.H → V.N
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point L.H}, DG 𝒞 x →
    DN 𝒞 (fun t => n (x t)) ∧ DN 𝒞 (fun t => i (x t)) ∧ DN 𝒞 (fun t => j (x t))
  pos : ∀ x, 0 < n x
  eq : ∀ x, power x (n x) * delta L.mark (i x) (j x) = 1

theorem fractions (L : Rational.Line V) : Nonempty (Fraction L) := by
  let Z := cross V V.omega (cross V V.omega V.omega)
  let R (f j : V.obj) := 0 < topN V j ∧ power (Point.read L.H f) (topN V j) *
    delta L.mark (topN V (π₁ V j)) (lowN V (π₁ V j)) = 1
  obtain ⟨_,m⟩ := V.defineRel L.H.carrier Z R (by
    apply DP.both (DP.ltN (DN.const _ _) (topD (DF.here _)))
    apply IU16410.DP.eqG _ (DG.const _ _)
    apply DG.mul (internal_power (DG.read DF.here1) (topD (DF.here _)))
    exact (internal_power (DG.const _ _) (topD (fieldDF _ true (DF.here _)))).mul
      (internal_power (DG.const _ _) (lowD (fieldDF _ true (DF.here _)))).inv)
  obtain ⟨f,b,e⟩ := select m (fun y _ => by
    obtain ⟨n,p,i,j,h⟩ := L.spans (Point.read L.H y)
    refine ⟨_,pair_mem n.nat (pair_mem i.nat j.nat),?_⟩
    simp only [R,topN,lowN,π₀_pair,π₁_pair,N.read_val]
    exact ⟨p,h⟩)
  have a (x : Point L.H) : R x.v (V.ev f x.v) := by rw [ev_map b x.mem];exact e _ x.mem
  refine ⟨⟨fun x => topN V (V.ev f x.v),fun x => topN V (π₁ V (V.ev f x.v)),
    fun x => lowN V (π₁ V (V.ev f x.v)),
    fun x => ⟨topD ((DF.const _ _).ev x.val),topD (fieldDF _ true ((DF.const _ _).ev x.val)),
      lowD (fieldDF _ true ((DF.const _ _).ev x.val))⟩,fun x => (a x).1,?_⟩⟩
  intro x
  simpa only [Point.read_v] using (a x).2

end Spread
end Interval
end IU1636.Relative
