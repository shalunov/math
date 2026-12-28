import SparseGraphs1636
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

def Valid (V : ZFCModel.{0}) (o S : V.obj) :=
  ∀ p, V.mem p S → π₁ V p ≠ o ∧ ∀ q, V.mem q S → π₀ V p = π₀ V q → π₁ V p = π₁ V q

theorem validD (V : ZFCModel.{0}) (o : V.obj) : Predicate V (Valid V o) := by
  unfold Predicate Valid
  cells1634

theorem graph_valid (I X o f : V.obj) : Valid V o (graph V I X o f) := by
  intro p h
  obtain ⟨_,n,e⟩ := graph_iff.mp h
  refine ⟨n,fun q g t => ?_⟩
  exact e.symm.trans ((congrArg (V.ev f) t).trans (graph_iff.mp g).2.2)

theorem valid_graph (e : V.mem o X) (l : V.mem S (Fin V (cross V I X))) (z : Valid V o S) :
    ∃ f, SparseMap V I X o f ∧ graph V I X o f = S := by
  obtain ⟨s,u⟩ := fin_iff.mp l
  obtain ⟨R,r⟩ := V.defineRel I X
    (fun i y => V.atPair S i y ∨ (y = o ∧ ¬ ∃ x, V.atPair S i x)) (by cells1634)
  obtain ⟨f,m,v⟩ := select r (by
    intro i _
    by_cases h : ∃ x, V.atPair S i x
    · obtain ⟨x,j⟩ := h
      obtain ⟨_,_,_,k,p⟩ := (cross_spec V _ _ _).mp (s _ j)
      exact ⟨x,(ordered_inj (M:=V) p).2.symm ▸ k,.inl j⟩
    exact ⟨_,e,.inr ⟨rfl,h⟩⟩)
  have pair (i) (h : V.mem i I) (x) : V.atPair S i x ↔ x ≠ o ∧ V.ev f i = x := by
    rw [ev_map m h]
    constructor
    · intro w
      obtain ⟨n,k⟩ := z _ w
      rw [π₁_pair] at n
      rcases v _ h with g|g
      · have a := k _ g (by rw [π₀_pair,π₀_pair])
        rw [π₁_pair,π₁_pair] at a
        exact ⟨n,a.symm⟩
      exact (g.2 ⟨_,w⟩).elim
    rintro ⟨n,rfl⟩
    exact (v _ h).resolve_right (fun w => n w.1)
  have p : graph V I X o f = S := by
    apply V.laws.ext
    intro y
    by_cases h : V.mem y (cross V I X)
    · obtain ⟨i,x,b,c,rfl⟩ := (cross_spec _ _ _ _).mp h
      exact (graph_pair b c).trans (pair i b x).symm
    exact iff_of_false (fun w => h (graph_iff.mp w).1) (fun w => h (s _ w))
  obtain ⟨B,b,j⟩ := image_family (φ:=π₀ V) (fieldDF _ false) S
  refine ⟨f,⟨m,finite_sub ?_ (finite_below j u)⟩,p⟩
  intro i h
  obtain ⟨a,n⟩ := support_iff.mp h
  exact (b _).mpr ⟨_,(pair i a _).mpr ⟨n,rfl⟩,π₀_pair _ _ _⟩
end Sparse
end Interval
end IU1636.Relative
