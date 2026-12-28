import EnvelopeRefine1636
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
namespace Envelope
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
open Basic Summands
open Heisenberg (Twist null row col both row_eq col_eq)
variable {Z' : Resolution.Integers V} {A' : Alphabet V} {B' : Sparse.Sum H I}
variable {u : Section G H} {U' : Foundation G} {J' : Partial u U'}

theorem dependent {P : V.N → V.obj → Prop} {T : V.N → V.obj → V.obj → Prop}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {k : 𝒳 → V.N} {l : 𝒳 → V.obj}, DN 𝒞 k → DF 𝒞 l →
      DP 𝒞 (fun t => P (k t) (l t)))
    (e : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {k : 𝒳 → V.N} {l r : 𝒳 → V.obj},
      DN 𝒞 k → DF 𝒞 l → DF 𝒞 r → DP 𝒞 (fun t => T (k t) (l t) (r t)))
    (a : V.mem f X) (h : P 0 f)
    (b : ∀ k l, P k l → ∃ r, V.mem r X ∧ P k.next r ∧ T k l r) :
    ∃ s, V.Map s V.omega X ∧ V.ev s V.empty = f ∧
      ∀ k : V.N, P k (V.ev s k.val) ∧ T k (V.ev s k.val) (V.ev s k.next.val) := by
  let R (z r) := P (topN V z) (π₁ V z) →
    P (topN V z).next r ∧ T (topN V z) (π₁ V z) r
  obtain ⟨w,c⟩ := V.defineRel (cross V V.omega X) X R
    ((d (topD DF.here1) (fieldDF V true DF.here1)).imp
      ((d (topD DF.here1).next (DF.here _)).both
        (e (topD DF.here1) (fieldDF V true DF.here1) (DF.here _))))
  obtain ⟨g,m,u⟩ := select c (fun z _ => by
    by_cases v : P (topN V z) (π₁ V z)
    · obtain ⟨r,i,j⟩ := b _ _ v
      exact ⟨r,i,fun _ => j⟩
    exact ⟨f,a,fun t => (v t).elim⟩)
  obtain ⟨s,i,j,k⟩ := TorsionPairs.recurse a m
  have q (n : V.N) : P n (V.ev s n.val) →
      P n.next (V.ev s n.next.val) ∧ T n (V.ev s n.val) (V.ev s n.next.val) := by
    have v := pair_mem n.nat (ev_mem i n.nat)
    rw [k,ev_map m v]
    have l := u _ v
    unfold R topN at l
    rwa [π₀_pair,π₁_pair,N.read_val] at l
  have y (n : V.N) : P n (V.ev s n.val) := by
    refine N.ind (P:=fun k => P k (V.ev s k.val))
      (d (DN.read (DF.input V)) ((DF.const _ _).ev (DN.read (DF.input V)))) ?_
      (fun k v => (q k v).1) n
    change P 0 (V.ev s V.empty)
    rwa [j]
  exact ⟨s,i,j,fun n => ⟨y n,(q n (y n)).2⟩⟩

end Envelope
end Interval
end IU1636.Relative
