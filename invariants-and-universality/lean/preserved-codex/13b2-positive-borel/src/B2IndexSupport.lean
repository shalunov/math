import B2CardinalBlock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

theorem countable_order_segment (o : V.Ordinal κ) (u : V.sub X κ)
    (b : V.AtMost X V.omega) :
    ∃ T c, V.mem T V.omegaOne ∧ V.Map c X T ∧ V.Onto c X T ∧ V.InjOn c X ∧
      ∀ x y, V.mem x X → V.mem y X → (V.mem (V.app c x) (V.app c y) ↔ V.mem x y) := by
  obtain ⟨T,c,t,m,v,i,l⟩ := ordinal_suborder o u
  obtain ⟨J,j⟩ := V.relate T X (V.env c) (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel T X J (fun a x => V.atPair c x a) at j
  have sm : V.AtMost T X := by
    apply disjoint_codes j
    · intro a h
      obtain ⟨x,k,rfl⟩ := v a h
      exact ⟨x,k,(m.2 _ k).2⟩
    exact fun _ _ _ _ _ _ p q => (map_at m p).symm.trans (map_at m q)
  refine ⟨T,c,?_,m,v,i,l⟩
  refine (V.ord_compare t V.laws.omegaOne_spec.1.1).resolve_left (fun sub => ?_)
  exact smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
    (IU16410.ZFCModel.trans (sub_bound sub) (IU16410.ZFCModel.trans sm b))

theorem orderedBlock.embed (h : orderedBlock V V.omegaOne J f)
    (o : V.Ordinal κ) (u : V.sub X κ) (b : V.AtMost X V.omega) :
    ∃ g, V.Map g X J ∧ V.InjOn g X ∧
      ∀ x y, V.mem x X → V.mem y X → (V.mem (V.app g x) (V.app g y) ↔ V.mem x y) := by
  obtain ⟨T,c,t,m,_,i,l⟩ := countable_order_segment o u b
  have a := V.laws.omegaOne_spec.1.1
  have d : V.Map c X V.omegaOne := ⟨m.1,fun _ p => ⟨a.1 _ t _ (m.2 _ p).1,(m.2 _ p).2⟩⟩
  obtain ⟨P,r⟩ := V.cartesian X J
  obtain ⟨g,q,_,w⟩ := internal_compose_graph d h.1 r
  have e : ∀ x, V.mem x X → V.app g x = V.app f (V.app c x) :=
    fun _ z => map_at q ((w _ _).mpr ⟨_,(d.2 _ z).2,(h.1.2 _ (d.2 _ z).1).2⟩)
  have asc : ∀ x y, V.mem x X → V.mem y X → V.mem x y → V.mem (V.app g x) (V.app g y) := by
    intro x y p k j
    rw [e _ p,e _ k]
    exact h.2.2 _ _ (d.2 _ p).1 (d.2 _ k).1 ((l _ _ p k).mpr j)
  have reverse : ∀ x y, V.mem x X → V.mem y X → V.mem (V.app g x) (V.app g y) → V.mem x y := by
    intro x y p k j
    rcases o.2.2 _ _ (u _ p) (u _ k) with z|z|z
    · subst y
      exact (not_self j).elim
    · exact z
    have v := asc y x k p z
    have r : V.mem (V.app g x) (V.pair (V.app g x) (V.app g y)) :=
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)
    have s : V.mem (V.app g y) (V.pair (V.app g x) (V.app g y)) :=
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)
    obtain ⟨b,u₀,n⟩ := V.laws.foundation _ (nonempty_set r)
    rcases (V.laws.pair_spec _ _ _).mp u₀ with rfl|rfl
    · exact (n _ v s).elim
    exact (n _ j r).elim
  refine ⟨g,q,?_,fun x y p k => ⟨reverse _ _ p k,asc _ _ p k⟩⟩
  intro x y p k z
  rcases o.2.2 _ _ (u _ p) (u _ k) with l|l|l
  · exact l
  · exact (not_self (z ▸ asc _ _ p k l)).elim
  exact (not_self (z ▸ asc _ _ k p l)).elim


end IU13B2.Dyadic.InternalTree.Loom
