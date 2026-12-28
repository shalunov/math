import OneCircleDual1636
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
namespace OneCircle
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
open Rational (Dual)
variable {L : Dual G H}

structure Entries (G D : GroupCode V) where
  val : V.obj → V.obj → Point G → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i j : 𝒳 → V.obj} {x : 𝒳 → Point G},
    DF 𝒞 i → DF 𝒞 j → DG 𝒞 x → DG 𝒞 (fun z => val (i z) (j z) (x z))
  linear : ∀ i j x y, val i j (x*y) = val i j x * val i j y

namespace Entries
variable (E : Entries G D)
def Universal :=
  ∀ I, V.AtMost I (V.power V.omega) → ∀ m : Entries G D,
    ∃ f, V.Map f I (Tag V) ∧ V.InjOn f I ∧ ∀ i, V.mem i I → ∀ j, V.mem j I →
      ∀ x, E.val (V.ev f i) (V.ev f j) x = m.val i j x

def Borel (P : Presentation V G.carrier) (R : Presentation V D.carrier) :=
  ∀ {Z A} {i j : V.obj → V.obj} {x : V.obj → Point G}, Family V Z A →
    (Charts.tags V).Plot Z A i → (Charts.tags V).Plot Z A j → Sample P Z A x →
      Sample R Z A (fun z => E.val (i z) (j z) (x z))

theorem codes (L : Dual G D) (I : V.obj) :
    ∃ f, V.Map f (cross V I I) L.H.carrier ∧ ∀ i, V.mem i I → ∀ j, V.mem j I → ∀ x,
      L.eval.val (Point.read L.H (V.ev f (V.ordered i j))) x = E.val i j x := by
  obtain ⟨_,r⟩ := V.defineRel (cross V I I) L.H.carrier
    (fun z y => ∀ x, L.eval.val (Point.read L.H y) x = E.val (π₀ V z) (π₁ V z) x)
    (IU16410.DP.allG (IU16410.DP.eqG
      (L.eval.df (DG.read DF.here1) (DG.read (DF.here _)))
      (E.df (fieldDF _ false DF.here2) (fieldDF _ true DF.here2) (DG.read (DF.here _)))))
  obtain ⟨f,m,e⟩ := select r (fun z _ => by
    obtain ⟨y,h⟩ := L.chars ⟨E.val (π₀ V z) (π₁ V z),fun x =>
      E.df (DF.const _ _) (DF.const _ _) x,E.linear _ _⟩
    exact ⟨_,y.mem,by rw [Point.read_v];exact h⟩)
  refine ⟨_,m,fun i b j c x => ?_⟩
  have a := e _ (pair_mem b c) x
  rw [π₀_pair,π₁_pair] at a
  rw [ev_map m (pair_mem b c)]
  exact a

theorem universal (u : Displays V) (s : V.AtMost G.carrier V.omega)
    (P : Presentation V G.carrier) (a : Abelian D) (l : Law p') :
    ∃ E : Entries G D, E.Borel P p' ∧ E.Universal := by
  obtain ⟨L⟩ := Rational.dual G a
  obtain ⟨Q,_,b⟩ := present L s P l
  obtain ⟨δ,k⟩ := Charts.decoder u Q
  let m : Entries G D := ⟨fun i j => L.eval.val (Point.read L.H (δ i j)),
    fun i j x => L.eval.df (DG.read (k.df i j)) x,fun i j => L.eval.right _⟩
  refine ⟨m,?_,?_⟩
  · intro Z A i j x t h e v
    exact b t (Law.read (k.measurable t h e)) v
  intro I r E
  obtain ⟨g,d,e⟩ := E.codes L I
  obtain ⟨f,y,z,w⟩ := k.read I r (fun i j => V.ev g (V.ordered i j))
    (fun i j => (DF.const _ g).ev (i.ordered j)) (fun _ _ s t => ev_mem d (pair_mem s t))
  refine ⟨f,y,z,?_⟩
  intro i p j q x
  change L.eval.val (Point.read L.H (δ _ _)) x = _
  rw [w i j p q,e i p j q]
end Entries
end OneCircle
end Interval
end IU1636.Relative
