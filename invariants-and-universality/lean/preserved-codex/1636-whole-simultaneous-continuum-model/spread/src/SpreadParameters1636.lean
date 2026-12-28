import SpreadDecode1636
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

structure FamilyHom (G H D : GroupCode V) where
  hom : Point G → Arrow H D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G} {y : 𝒳 → Point H},
    DG 𝒞 x → DG 𝒞 y → DG 𝒞 (fun t => (hom (x t)).val (y t))

theorem parameters (Z : Integers V) (B : Sparse.Sum Z.G I) (d : Abelian D)
    (φ : Point G → V.obj → Point D)
    (u : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G} {i : 𝒳 → V.obj},
      DG 𝒞 x → DF 𝒞 i → DG 𝒞 (fun t => φ (x t) (i t))) :
    ∃ T : FamilyHom G B.H D, ∀ x i, V.mem i I → (T.hom x).val (B.atom i Z.gen) = φ x i := by
  obtain ⟨M,e⟩ := V.map_space B.H.carrier D.carrier
  let R (x f) := TorsionPairs.Linear B.H D f ∧ ∀ i, V.mem i I →
    Residue.read D f (B.atom i Z.gen) = φ (Point.read G x) i
  obtain ⟨_,k⟩ := V.defineRel G.carrier M R (by
    apply DP.both (TorsionPairs.linD _ _ (DF.here _))
    apply DP.every
    apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
    exact IU16410.DP.eqG (Residue.readD DF.here1 (B.atomD (DF.here _) (DG.const _ _)))
      (u (DG.read DF.here1.up) (DF.here _)))
  obtain ⟨f,m,h⟩ := select k (fun x _ => by
    obtain ⟨q,w⟩ := Resolution.free Z B d (φ:=φ (Point.read G x))
      (fun i => (u (DG.const _ _) i).val)
    obtain ⟨r,a,b,c⟩ := TorsionPairs.encode q
    exact ⟨r,(e _).mpr a,b,fun i t => (c _).trans (w _ t)⟩)
  have a (x : Point G) : R x.v (V.ev f x.v) := by rw [ev_map m x.mem];exact h _ x.mem
  let p (x : Point G) : Arrow B.H D :=
    ⟨Residue.read D (V.ev f x.v),fun t => Residue.readD (DF.const _ _) t,(a x).1⟩
  refine ⟨⟨p,fun x y => Residue.readD ((DF.const _ _).ev x.val) y⟩,?_⟩
  intro x i b
  simpa only [Point.read_v] using (a x).2 i b

end Spread
end Interval
end IU1636.Relative
