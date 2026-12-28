import FragBoundary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

open StemCode FixLabels
variable {π e d r B₀ R I N : V.obj} {W : Stock V}

def missing : Formula :=
  .all (.imp (.mem 0 1) (.imp (.all (.imp (.mem 0 1) (.mem 3 0))) .bot))

theorem missing_iff (V : ZFCModel.{0}) (A g x : V.obj) :
    Sat V A (push g (V.env x)) missing ↔
    ∀ z, V.mem z A → V.mem z g → (∀ y, V.mem y A → V.mem y z → V.mem x y) → False :=
  Iff.rfl

namespace Slice
variable (u : Slice V H A T f l)
include u

theorem app_closed (m : missing ∈ l) (k : V.Map g X Y) (a : V.mem g A)
    (b : V.mem x A) (c : V.mem x X) : V.mem (V.app g x) A := by
  by_contra h
  have eq := (u.d.hull.agreement missing m (push g (V.env x)) (by
    rintro (_|i)
    · exact a
    exact b))
  rw [missing_iff,missing_iff] at eq
  have pair := (k.2 _ c).2
  refine eq.mp ?_ _ (u.trans _ (u.d.hull.inside _ a) _ pair) pair ?_
  · intro z n w t
    obtain ⟨i,j,rfl⟩ := k.1 _ w
    have r := t _ (u.d.pair_members n).1 ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
    have l : x = i := ((V.laws.pair_spec _ _ _).mp r).elim id id
    subst i
    exact h (u.d.unpack n).2
  intro y _ p
  rcases (V.laws.pair_spec _ _ _).mp p with rfl|rfl
  · exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)

theorem map_collapse (m : missing ∈ l) (k : V.Map g X Y) (a : V.mem g A)
    (b : V.mem X A) (c : V.mem Y A) :
    V.Map (V.app f g) (V.app f X) (V.app f Y) ∧
    ∀ x, V.mem x A → V.mem x X →
      V.app (V.app f g) (V.app f x) = V.app f (V.app g x) := by
  have row (x) (l : V.mem x A) (n : V.mem x X) :
      V.mem (V.app f (V.app g x)) (V.app f Y) ∧
      V.atPair (V.app f g) (V.app f x) (V.app f (V.app g x)) := by
    have y := u.app_closed m k a l n
    exact ⟨(u.d.reflects y c).mpr (k.2 _ n).1,(u.d.graph_entry a l y).mpr (k.2 _ n).2⟩
  have inside (z) (w : V.mem z (V.app f g)) :
      ∃ i, V.mem i A ∧ V.mem i X ∧ z = V.ordered (V.app f i) (V.app f (V.app g i)) := by
    obtain ⟨j,v,t,rfl⟩ := (u.d.graph.image a).mp w
    obtain ⟨i,p,rfl⟩ := k.1 _ t
    exact ⟨i,(u.d.unpack v).1,p,u.d.ordered v⟩
  have app (x) (l : V.mem x A) (n : V.mem x X) :
      V.app (V.app f g) (V.app f x) = V.app f (V.app g x) := by
    apply V.laws.application _ _ _ (row _ l n).2
    intro w p
    obtain ⟨i,v,_,e⟩ := inside _ p
    obtain ⟨h₁,h₂⟩ := ordered_inj (M := V) e
    have t := u.d.injective _ _ l v h₁
    subst i
    exact h₂
  refine ⟨⟨?_,?_⟩,app⟩
  · intro z w
    obtain ⟨i,v,p,rfl⟩ := inside _ w
    exact ⟨_,(u.d.reflects v b).mpr p,by rw [app _ v p]⟩
  intro z w
  obtain ⟨i,v,p,rfl⟩ := (u.d.graph.image b).mp w
  rw [app _ v p]
  exact row _ v p
end Slice

end IU13B2.Dyadic.Fragment
