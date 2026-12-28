import EssentialFactor1636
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
namespace Essential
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
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}

variable (B : Sparse.Sum C.G I)
theorem rows (b : Bilinear C.G G H) (r : Covers (C:=C) b)
    (a : Abelian D) (d : Divisible D) (w : Bilinear B.H G D) :
    ∃ φ : V.obj → Point H → Point D, Coefficients φ ∧ Preserves I φ ∧
      ∀ i, V.mem i I → ∀ t x, φ i (b.val t x) = w.val (B.atom i t) x := by
  obtain ⟨M,u⟩ := V.map_space H.carrier D.carrier
  let R (i f) := TorsionPairs.Linear H D f ∧ ∀ t x,
    Residue.read D f (b.val t x) = w.val (B.atom i t) x
  obtain ⟨_,k⟩ := V.defineRel I M R (by
    apply DP.both (TorsionPairs.linD _ _ (DF.here _))
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (Residue.readD DF.here2 (b.df (DG.read DF.here1) (DG.read (DF.here _))))
      (w.df (B.atomD DF.here3 (DG.read DF.here1)) (DG.read (DF.here _))))
  obtain ⟨f,m,e⟩ := select k (fun i _ => by
    let s : Bilinear C.G G D := ⟨fun t x => w.val (B.atom i t) x,
      fun t x => w.df (B.atomD (DF.const _ _) t) x,
      fun _ _ _ => by rw [B.atom_mul,w.left],fun t => w.right _⟩
    obtain ⟨p,y⟩ := r D a d s
    obtain ⟨q,v,z,g⟩ := TorsionPairs.encode p
    exact ⟨_,(u _).mpr v,z,fun t x => (g _).trans (y t x)⟩)
  have h (i) (u : V.mem i I) : R i (V.ev f i) := by rw [ev_map m u];exact e _ u
  exact ⟨fun i => Residue.read D (V.ev f i),fun i z => Residue.readD ((DF.const _ _).ev i) z,
    fun _ v => (h _ v).1,fun _ v => (h _ v).2⟩

def Records (B : Sparse.Sum C.G (V.power V.omega)) (w : Bilinear G H D) :=
  ∃ (p : Arrow G B.H) (b : Bilinear C.G H B.H)
      (φ : V.obj → Point B.H → Point D) (u : Bilinear B.H H D),
    Function.Injective p.val ∧ Coefficients φ ∧ Preserves (V.power V.omega) φ ∧
    (∀ i, V.mem i (V.power V.omega) → ∀ t x, φ i (b.val t x) = u.val (B.atom i t) x) ∧
    ∀ x y, u.val (p.val x) y = w.val x y

theorem records (C : Circle V) (B : Sparse.Sum C.G (V.power V.omega))
    (g : Abelian G) (t : All G) (l : V.AtMost G.carrier (V.power V.omega))
    (a : Abelian H) (c : Clear H) (m : V.AtMost H.carrier (V.power V.omega))
    (d : Abelian D) (v : Divisible D) (w : Bilinear G H D) : Records (C:=C) B w := by
  obtain ⟨p,i⟩ := into (C:=C) B g l t
  obtain ⟨u,e⟩ := Rational.extend_first a c B.abelian d v p w (fun x h y => by
    rw [i (h.trans p.one.symm)];exact (Residue.left w y).one)
  obtain ⟨b,r⟩ := cover C B a c m
  obtain ⟨φ,h,k,z⟩ := rows (C:=C) B b r d v u
  exact ⟨p,b,φ,u,i,h,k,z,e⟩
end Essential
end Interval
end IU1636.Relative
