import BorelFunctionsSpace1636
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
namespace BorelFunctions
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
variable {C₂ : Cube D X} {t' : Point C₂.H}

def Roots (P : Presentation V G.carrier) :=
  ∀ n : V.N, 0 < n → ∃ f : Point G → Point G,
    (∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DG 𝒞 (fun z => f (x z))) ∧
    (∀ {Z A} {x : V.obj → Point G}, Family V Z A → Sample P Z A x → Sample P Z A (fun t => f (x t))) ∧
    ∀ x, power (f x) n = x

theorem Roots.div (h : Roots P₁) : Divisible G := by
  intro n u x
  obtain ⟨_,_,_,e⟩ := h n u
  exact ⟨_,e x⟩

theorem Space.divisible (S : Space P' p') (h : Roots p') : Divisible S.H := by
  intro n u x
  obtain ⟨f,d,b,e⟩ := h n u
  let φ (i) := f (S.val x i)
  have l : InternalFn V (fun i => (φ i).v) := fun i => (d (S.df (DG.const _ _) i)).val
  have m : Borel P' p' φ := fun a p => b a (S.borel x a p)
  refine ⟨S.put φ,S.ext (fun i v => ?_)⟩
  rw [S.pow v,S.at_put l m v]
  exact e _

theorem countable (c : V.AtMost G.carrier V.omega) (d : Divisible G)
    (P : Presentation V G.carrier) : Roots P := by
  intro n u
  obtain ⟨f,m,h,_⟩ := choose_root d u
  refine ⟨Residue.read G f,fun a => Residue.readD (DF.const _ _) a,?_,h⟩
  intro Z A x a b
  exact Law.read (Palette.discrete (β:=V.ev f) c a b
    (fun t => (DF.const _ _).ev t) (fun _ e => ev_mem m e) P)

theorem array (C : Cube G I) (s : V.AtMost I V.omega) (r : Roots P₁) :
    Roots (P₁.array s C.carrier) := by
  intro n u
  obtain ⟨f,d,b,e⟩ := r n u
  let φ (x : Point C.H) (i) := (f (C.get x i)).v
  have h (x) : InternalFn V (φ x) := fun i => (d (C.df (DG.const _ _) i)).val
  let g (x) : Point C.H := ⟨vec V I (φ x),(C.carrier _).mpr (vector (h x) (fun _ _ => Point.mem _))⟩
  have j (x) (i) (a : V.mem i I) : V.ev (g x).v i = (f (C.get x i)).v := by
    rw [ev_map (C.map _) a]
    exact Interval.value (h x) a
  have t : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point C.H},
      DG 𝒞 x → DG 𝒞 (fun z => g (x z)) := by
    intro _ _ x a
    exact vectorsDF (φ:=fun z => φ (x z)) (fun _ => h _) (d (C.df a.up.up (DF.here _))).val
  refine ⟨g,t,?_,?_⟩
  · intro Z A x a m
    apply P₁.assemble _ _ (fun i => (t (m.dg i)).val) (fun _ _ => C.map _)
    intro i l
    have z : Sample P₁ Z A (fun w => C.get (x w) i) := Law.read (P₁.project _ _ a m l)
    exact plot_congr _ (b a z) (fun q => (t (m.dg q)).val.ev (DF.const _ _)) (fun _ _ => (j _ i l).symm)
  intro x
  apply C.ext
  intro i a
  have k : C.get (g x) i = f (C.get x i) := Point.ext ((point_v (C.map _) a).trans (j _ _ a))
  rw [C.repeat_at a,k,e]

theorem output (V : ZFCModel.{0}) :
    ∃ (D : GroupCode V) (P : Presentation V D.carrier), Abelian D ∧ Roots P ∧ Law P ∧
    ∀ G : GroupCode V, Abelian G → V.AtMost G.carrier (V.power V.omega) → ∃ f, IU16410.Embedding G D f := by
  obtain ⟨T⟩ := circle V
  obtain ⟨N⟩ := tree V
  obtain ⟨C⟩ := cube T.swap N.nodes
  obtain ⟨P⟩ := Palette.present T.count T.G.unit_mem
  exact ⟨_,_,C.swap,array C N.small (countable T.count T.divisible P),
    Palette.array_law C N.small (Palette.law T.count P),fun _ a b => C.embed a b⟩
end BorelFunctions
end Interval
end IU1636.Relative
