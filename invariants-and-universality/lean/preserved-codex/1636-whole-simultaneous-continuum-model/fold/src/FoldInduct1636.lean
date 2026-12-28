import SparseInsertion1636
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
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}

theorem induct {ρ : V.obj → Prop} (d : Predicate V ρ) (zero : ρ V.empty)
    (step : ∀ Y x, V.sub Y I → FiniteSet V Y → V.mem x I → ¬V.mem x Y →
      ρ Y → ρ (V.adjoin Y x)) (a : V.sub X I) (h : FiniteSet V X) : ρ X := by
  obtain ⟨E,b⟩ := V.defineSet (V.power I) ρ d
  have w (Y) (u : V.sub Y I) : V.mem Y E ↔ ρ Y :=
    (b _).trans (and_iff_right ((V.laws.power_spec _ _).mpr u))
  obtain ⟨n,t,f⟩ := h
  suffices ∀ k : V.N, ∀ Y, V.sub Y I → V.Equinum Y k.val → V.mem Y E from
    (w _ a).mp (this ⟨n,t⟩ _ a f)
  apply N.ind (P:=fun k => ∀ Y, V.sub Y I → V.Equinum Y k.val → V.mem Y E)
  · apply DP.every
    apply DP.imp (DP.sub (DF.here _) (DF.const _ _))
    exact (DP.equi (DF.here _) (DN.read (DF.input V).up)).imp (DP.mem (DF.here _) (DF.const _ _))
  · intro Y u q
    exact (w _ u).mpr ((empty_count q).symm ▸ zero)
  intro k ih Y u q
  obtain ⟨x,C,i,l,m⟩ := remove_point q
  have v : V.sub C I := fun _ j => u _ ((m _).mpr (.inl j))
  have e := ih _ v l
  by_cases y : V.mem x C
  · have z : Y = C := by
      apply V.laws.ext
      intro j
      exact (m _).trans ⟨fun w => w.elim id (fun a => a.symm ▸ y),Or.inl⟩
    exact z.symm ▸ e
  have z : Y = V.adjoin C x := V.laws.ext _ _ (fun j => (m _).trans (V.adjoin_iff _ _ _).symm)
  exact (w _ u).mpr (z.symm ▸ step _ _ v ⟨_,k.nat,l⟩ (u _ i) y ((w _ v).mp e))

theorem ext (B' : Sparse.Sum G I) (x : Point B'.H) (h : V.sub (Sparse.support V I G.id x.v) S)
    (a : V.mem i I) (b : ¬ V.mem i S) : B'.get x i = 1 := by
  by_contra n
  exact b (h _ (support_iff.mpr ⟨a,(B'.nonzero a x).mpr n⟩))
end Fold
end Interval
end IU1636.Relative
