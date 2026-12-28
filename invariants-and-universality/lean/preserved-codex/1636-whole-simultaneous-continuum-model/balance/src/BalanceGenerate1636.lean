import BalanceBasic1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable {s : Letters G}

theorem legal_space (s : Letters G) : ∃ X, ∀ x, V.mem x X ↔ Legal s x := by
  obtain ⟨M,m⟩ := V.map_space (coords V) G.carrier
  obtain ⟨X,h⟩ := V.defineSet M (fun x => Eligible s (sectionAt G x)) (eligibleDP s (DF.input V))
  exact ⟨X,fun _ => (h _).trans (and_congr (m _) Iff.rfl)⟩

theorem Signature.closure (a : Signature s K μ) (k' : V.mem k K)
    (u : Legal s x) (v : Legal s y) : Legal s (rows V μ k x y) := by
  obtain ⟨_,b,h⟩ := a.acts _ k'
  exact ⟨vector (opFn (binary a.df k) x y)
    (fun _ e => a.closed _ k' (ev_mem u.1 e) (ev_mem v.1 e)),
    (b.legal u.2 v.2).transfer (fun _ t => (a.row_at k' u v h t).symm)⟩

structure Part (s : Letters G) (K X : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) : Prop where
  sig : Signature s K μ
  legal : ∀ ⦃x⦄, V.mem x X → Legal s x
  zero : V.mem (neutral G) X
  closed : Equations.Closed V K X (rows V μ)

theorem Signature.generate (a : Signature s K μ) (b : V.AtMost K V.omegaTwo)
    (m : ∀ x, V.mem x A → Legal s x) (l : V.AtMost A V.omegaTwo) :
    ∃ X, V.sub A X ∧ V.AtMost X V.omegaTwo ∧ Part s K X μ := by
  obtain ⟨W,w⟩ := legal_space s
  have c : Equations.Closed V K W (rows V μ) :=
    fun _ k _ _ x y => (w _).mpr (a.closure k ((w _).mp x) ((w _).mp y))
  have u : V.sub (join V A (V.singleton (neutral G))) W := by
    intro x p
    apply (w _).mpr
    rw [join_iff,V.singleton_iff_mem] at p
    rcases p with j|rfl
    · exact m _ j
    exact unit_legal s
  obtain ⟨X,q,t,p,r⟩ := Expansion.generate (internal a.df _) c b u
    (join_bound (inf_two V) l (finite_low (V.finite_single _) (inf_two V)))
  exact ⟨X,fun _ h => q _ ((join_iff V _ _ _).mpr (.inl h)),p,a,fun _ h => (w _).mp (t _ h),
    q _ ((join_iff V _ _ _).mpr (.inr ((V.singleton_iff_mem _ _).mpr rfl))),r⟩

theorem Part.respect (a : Part s K X μ) : Preserves s K X (rows V μ) := by
  intro k x y u v l hx hy hu hv p q
  obtain ⟨_,b,h⟩ := a.sig.acts _ l
  exact ((Eqn.of_eq s (fun _ m => a.sig.row_at l (a.legal hx) (a.legal hy) h m)).trans
    (b.descend p q (a.legal hx).2 (a.legal hu).2 (a.legal hy).2)).trans
      (Eqn.of_eq s (fun _ m => (a.sig.row_at l (a.legal hu) (a.legal hv) h m).symm))

theorem Part.theory (a : Part s K X μ) (h : Equations.Satisfies V K E G.carrier G.id μ) :
    Equations.Satisfies V K E X (neutral G) (rows V μ) :=
  Equations.subpower (fun _ t => (a.legal t).1) (fun _ t => silent_at G.unit_mem t)
    (fun k l _ _ u v _ t => powerVal (binary a.sig.df k) (a.sig.closed k l)
      (a.legal u).1 (a.legal v).1 t) h

end Balance
end Interval
end IU1636.Relative
