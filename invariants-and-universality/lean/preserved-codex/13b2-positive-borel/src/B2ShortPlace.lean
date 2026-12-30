import B2ShortGood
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

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

structure shortPlace (V : ZFCModel.{0}) (X J i j h : V.obj) : Prop where
  base : V.mem i J
  top : V.mem j J
  high : V.mem i j
  map : V.Map h X J
  order : ∀ x y, V.mem x X → V.mem y X →
    (V.mem (V.app h x) (V.app h y) ↔ V.mem x y)
  inside : ∀ x, V.mem x X → ¬ V.mem (V.app h x) i ∧ V.mem (V.app h x) j

theorem internalBlock.place (l : internalBlock V B γ J f)
    (o : V.Ordinal κ) (u : V.sub X κ) (b : V.AtMost X V.omega) :
    ∃ i j h, shortPlace V X J i j h := by
  obtain ⟨T,c,t,m,_,_,a⟩ := countable_order_segment o u b
  have w := V.laws.omegaOne_spec
  have x₀ := w.1.1.1 _ w.2.1 _ V.laws.infinity.1.1
  have y := next_index_inside t
  have mz : V.sub T V.omegaOne := w.1.1.1 _ t
  have mc : V.Map c X V.omegaOne := ⟨m.1,fun _ v => ⟨mz _ (m.2 _ v).1,(m.2 _ v).2⟩⟩
  obtain ⟨P,p⟩ := V.cartesian X J
  obtain ⟨h,q,_,eq⟩ := internal_compose_graph mc l.1.1 p
  have r x (v : V.mem x X) : V.app h x = V.app f (V.app c x) :=
    map_at q ((eq _ _).mpr ⟨_,(m.2 _ v).2,(l.1.1.2 _ (mc.2 _ v).1).2⟩)
  have z : V.mem V.empty (V.succ T) := by
    apply (V.mem_succ _ _).mpr
    rcases w.1.1.2.2 _ _ x₀ t with e|e|e
    · exact .inr e
    · exact .inl e
    exact (V.laws.empty_spec _ e).elim
  refine ⟨_,_,h,(l.1.1.2 _ x₀).1,(l.1.1.2 _ y).1,l.1.2.2 _ _ x₀ y z,q,?_,?_⟩
  · intro x y p q
    rw [r _ p,r _ q,← a _ _ p q]
    have v := (mc.2 _ p).1
    have w' := (mc.2 _ q).1
    refine ⟨?_,l.1.2.2 _ _ v w'⟩
    intro b
    rcases w.1.1.2.2 _ _ v w' with e|e|e
    · exact (not_self (e ▸ b : V.mem (V.app f (V.app c y)) (V.app f (V.app c y)))).elim
    · exact e
    exact (not_self ((l.2.1 _ (l.1.1.2 _ v).1).1.1 _ (l.1.2.2 _ _ w' v e) _ b)).elim
  intro x p
  rw [r _ p]
  have v := (mc.2 _ p).1
  refine ⟨?_,l.1.2.2 _ _ v y ((V.mem_succ _ _).mpr (.inl (m.2 _ p).1))⟩
  intro b
  rcases w.1.1.2.2 _ _ x₀ v with e|e|e
  · rw [e] at b
    exact not_self b
  · exact not_self ((l.2.1 _ (l.1.1.2 _ v).1).1.1 _ (l.1.2.2 _ _ x₀ v e) _ b)
  exact V.laws.empty_spec _ e

end IU13B2.Dyadic.InternalTree.Loom
