import LabelledOperate1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

def Contains (G' Q : Space s) (γ δ : V.obj → V.obj → V.obj) :=
  ∃ r, V.Map r G'.X Q.X ∧ V.InjOn r G'.X ∧ Linear G' Q (V.ev r) ∧
    ∀ ⦃x y⦄, V.mem x G'.X → V.mem y G'.X → V.ev r (γ x y) = δ (V.ev r x) (V.ev r y)

def Universal (Q : Space s) (L E : V.obj) (lie : Bool) (δ : V.obj → V.obj → V.obj) :=
  V.AtMost Q.X V.omegaTwo ∧ Legal Q L E lie δ ∧ ∀ (G' : Space s) (γ : V.obj → V.obj → V.obj),
    V.AtMost G'.X V.omegaTwo → Legal G' L E lie γ → Contains G' Q γ δ

theorem null_space (s : Scalars V) : ∃ Q : Space s,
    V.AtMost Q.X V.omegaTwo ∧ ∀ x, V.mem x Q.X → x = Q.O := by
  let P := line s
  have a : Interpolation.Sub P (V.singleton P.O) := by
    refine ⟨?_,(V.singleton_iff_mem _ _).mpr rfl,?_,?_⟩
    · intro x p
      obtain rfl := (V.singleton_iff_mem _ _).mp p
      exact P.zero
    · intro x y p q
      obtain rfl := (V.singleton_iff_mem _ _).mp p
      obtain rfl := (V.singleton_iff_mem _ _).mp q
      exact (V.singleton_iff_mem _ _).mpr (P.right P.zero)
    intro k x h p
    obtain rfl := (V.singleton_iff_mem _ _).mp p
    exact (V.singleton_iff_mem _ _).mpr (P.sz h)
  exact ⟨subspace P a,finite_low (V.finite_single _) (inf_two V),
    fun _ h => (V.singleton_iff_mem _ _).mp h⟩

theorem null_map (d : Bilinear G' G' G' γ) (h : ∀ x, V.mem x G'.X → x = G'.O) (Q : Space s) :
    Contains G' Q γ (fun _ _ => Q.O) := by
  obtain ⟨r,m,t⟩ := V.func G'.X Q.X (fun _ => Q.O) (DF.const _ _) (fun _ _ => Q.zero)
  refine ⟨r,m,fun _ _ a b _ => (h _ a).trans (h _ b).symm,
    ⟨fun u => (DF.const _ _).ev u,fun _ a => ev_mem m a,t _ G'.zero,?_,?_⟩,
    fun _ _ a b => t _ ((d.right a).into b)⟩
  · intro x y a b
    rw [t _ (G'.add a b),t _ a,t _ b,Q.right Q.zero]
  intro k x a b
  rw [t _ (G'.smul a b),t _ b,Q.sz a]

theorem null_host (u : Alphabet V.toSets s.base L) (p : ∀ x, V.mem x U ↔ R'.Relator L E x)
    (k : ¬R'.Clear U) (lie : Bool) : ∃ Q : Space s, ∃ δ, Universal Q L E lie δ := by
  obtain ⟨Q,b,n⟩ := null_space s
  have e : ¬∃ x, V.mem x Q.X ∧ x ≠ Q.O := by
    rintro ⟨x,a,c⟩
    exact c (n _ a)
  refine ⟨Q,fun _ _ => Q.O,b,
    ⟨⟨zero_bilinear Q,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,fun _ _ _ => rfl,Free.trivial e⟩,?_⟩
  intro G' γ _ d
  refine null_map d.toBilinear ?_ Q
  intro x a
  by_contra h
  exact k (fun _ j _ z => Free.clear u d.toTripleFree d.models ((p _).mp j) z ⟨x,a,h⟩)

end Labelled
end Interval
end IU1636.Relative
