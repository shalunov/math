import TreeCompile
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

namespace Atomic
variable (h : Atomic W H A U f p F g forms)
include h

theorem sum (i : V.mem a F) : V.sub a (V.sUnion F) := (h.hull.master.extendsFilter _ i).2.2

theorem finite_hand (b : V.mem (V.ordered s J) (V.app f W.Q)) :
    ∃ a, V.mem a F ∧ ∀ x, V.mem x J → Has V a x := by
  have d := h.hull.ready.candidate
  have u := (d.slice.d.stock W d.second).mp b
  have fin := ((W.handsets _).mp ((stock_pair W _ _).mp u.1).2.1).2
  obtain ⟨B,r⟩ := V.cut (V.power J) (V.env F)
    (fun e => ∃ a, V.mem a (e 1) ∧ ∀ x, V.mem x (e 0) → Has V a x) (by unfold Has; int16410)
  change ∀ z, V.mem z B ↔ V.mem z (V.power J) ∧ ∃ a, V.mem a F ∧ ∀ x, V.mem x z → Has V a x at r
  have l : V.mem J B := by
    apply closed_finite _ _ (refl J) fin
    · obtain ⟨a,p⟩ := h.hull.master.filter.nonempty
      exact (r _).mpr ⟨(V.laws.power_spec _ _).mpr (fun _ v => (V.laws.empty_spec _ v).elim),
        _,p,fun _ v => (V.laws.empty_spec _ v).elim⟩
    intro K x k m
    obtain ⟨w,a,i,t⟩ := (r _).mp k
    obtain ⟨_,y,g⟩ := (V.laws.union_spec _ _).mp (h.hull.tape.2 _ (h.hull.hand b _ m)).2
    obtain ⟨_,v,u,l⟩ := h.lower_two i y
    refine (r _).mpr ⟨(V.laws.power_spec _ _).mpr ?_,_,v,?_⟩
    · intro z n
      rcases (V.adjoin_iff _ _ _).mp n with e|rfl
      · exact (V.laws.power_spec _ _).mp w _ e
      exact m
    intro z n
    rcases (V.adjoin_iff _ _ _).mp n with e|rfl
    · obtain ⟨_,o⟩ := t _ e
      exact ⟨_,u.2.2 _ o⟩
    exact ⟨_,l.2.2 _ g⟩
  exact ((r _).mp l).2

theorem order (b : V.mem (V.ordered s J) (V.app f W.Q))
    (c : V.mem (V.ordered t K) (V.app f W.Q)) :
    Compare V V.omega (V.app f (C V)) (V.sUnion F) s J t K ↔
      ∃ a, V.mem a F ∧ Compare V V.omega (C V) a s J t K := by
  have d := h.hull.ready.candidate
  have w := d.slice
  have z := w.d.transitive
  have u := z _ (w.d.maps.1.2 _ d.second).1
  constructor
  · intro l
    obtain ⟨_,i,e⟩ := h.finite_hand c
    refine ⟨_,i,revert_compare h.hull.master.master.valid (h.sum i) e ⟨l.1,l.2.1,?_⟩⟩
    intro x hx
    obtain ⟨_,a,r,v⟩ := l.2.2 _ hx
    exact ⟨_,(w.reals.mp a).2,r,(w.tests_iff (components z (u _ b)).1 (components z (u _ c)).1).mp v⟩
  rintro ⟨a,i,e⟩
  refine ⟨e.1,e.2.1,?_⟩
  intro x hx
  obtain ⟨_,_,r,v⟩ := e.2.2 _ hx
  exact ⟨_,(w.support (h.hull.master.filter.sub _ i) r).2,h.sum i _ r,
    (w.tests_iff (components z (u _ b)).1 (components z (u _ c)).1).mpr v⟩
end Atomic

end IU13B2.Dyadic.InternalTree
