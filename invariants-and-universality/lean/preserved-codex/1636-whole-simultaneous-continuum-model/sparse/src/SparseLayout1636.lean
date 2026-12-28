import SparseFunctional1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}

variable {Q' : Presentation V I} {R' : Presentation V Y}

/-- The plot criterion is invariant under the chosen enumeration of
the nonzero graph. -/
structure Layout (Q : Presentation V I) (P : Presentation V X) (o : V.obj)
    (R : Presentation V Y) : Prop where
  default : V.mem o X
  domain : ∀ f, V.mem f Y ↔ SparseMap V I X o f
  criterion : ∀ {Z A} {α : V.obj → V.obj}, Family V Z A →
    (R.Plot Z A α ↔ InternalFn V α ∧ (∀ t, V.mem t Z → V.mem (α t) Y) ∧
      Nonempty (Listing (pair Q P) Z A (fun t => graph V I X o (α t))))

theorem layout (Q' : Presentation V I) (P' : Presentation V X)
    (e : V.mem o X) (m : ∀ f, V.mem f Y ↔ SparseMap V I X o f) :
    ∃ R' : Presentation V Y, Layout Q' P' o R' := by
  obtain ⟨F,s⟩ := subsets (pair Q' P').low
  obtain ⟨b⟩ := to_subset e m
  let r := Charts.restrict _ (subset_ok s e) (subset_nil _ _ _ _)
  refine ⟨change r b,e,m,?_⟩
  intro Z A α a
  constructor
  · intro h
    have v : (chart (pair Q' P') s).Plot Z A (fun t => graph V I X o (α t)) :=
      ⟨fun t => b.df (h.1 t),fun _ w => graph_fin ((m _).mp (h.2.1 _ w)),h.2.2⟩
    exact ⟨h.1,h.2.1,((plots s a).mp v).2⟩
  rintro ⟨d,u,⟨q⟩⟩
  exact ⟨d,u,q.signal a s⟩

namespace Layout
variable (m' : Layout Q' P' o R')
include m'

theorem map (h : R'.Plot Z A α) (s : V.mem t Z) : V.Map (α t) I X :=
  ((m'.domain _).mp (h.2.1 _ s)).1

theorem evaluate (a : Family V Z A) (h : R'.Plot Z A α) (v : Q'.Plot Z A β) :
    P'.Plot Z A (fun t => V.ev (α t) (β t)) := by
  obtain ⟨_,_,⟨q⟩⟩ := (m'.criterion a).mp h
  refine ⟨fun t => (h.1 t).ev (v.1 t),fun _ w => ev_mem (m'.map h w) (v.2.1 _ w),?_⟩
  intro i k
  have w := q.occurs (ψ:=fun t p => π₀ V p = β t) a
    (fun t p => DP.eq (fieldDF _ false p) (v.1 t))
    (fun _ g => Q'.equal_plot a (fst _ _ a g) v)
  have b := q.occurs (ψ:=fun t p => π₀ V p = β t ∧ V.mem i (P'.put (π₁ V p))) a
    (fun t p => (DP.eq (fieldDF _ false p) (v.1 t)).both
      (DP.mem (DF.const _ _) (P'.encode (fieldDF _ true p))))
    (fun _ g => a.both (Q'.equal_plot a (fst _ _ a g) v) ((snd _ _ a g).2.2 _ k))
  refine (a.either b (a.both (a.negate w) (constant a (V.mem i (P'.put o))))).congr ?_
  dsimp only
  intro t u
  have exists_entry (n : V.ev (α t) (β t) ≠ o) :=
    (graph_pair (f:=α t) (v.2.1 _ u) (ev_mem (m'.map h u) (v.2.1 _ u))).mpr ⟨n,rfl⟩
  constructor
  · rintro (⟨p,g,e,j⟩|⟨l,j⟩)
    · have d := (graph_iff.mp g).2.2
      rw [e] at d
      exact d.symm ▸ j
    have d : V.ev (α t) (β t) = o :=
      Classical.byContradiction fun n => l ⟨_,exists_entry n,π₀_pair _ _ _⟩
    exact d.symm ▸ j
  intro j
  by_cases d : V.ev (α t) (β t) = o
  · refine .inr ⟨?_,d ▸ j⟩
    rintro ⟨p,g,e⟩
    obtain ⟨_,n,z⟩ := graph_iff.mp g
    rw [e,d] at z
    exact n z.symm
  exact .inl ⟨_,exists_entry d,π₀_pair _ _ _,by rw [π₁_pair];exact j⟩
end Layout
end Sparse
end Interval
end IU1636.Relative
