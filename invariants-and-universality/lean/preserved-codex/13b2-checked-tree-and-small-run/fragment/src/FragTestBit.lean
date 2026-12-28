import FragActual
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

namespace Bits
open Cross (numeral)
variable {n d m a' b' : Nat} {s u v : V.obj}

theorem one_nat (V : ZFCModel.{0}) : V.mem V.one V.omega :=
  V.laws.infinity.1.2 _ V.laws.infinity.1.1

theorem apart (V : ZFCModel.{0}) : ¬V.mem V.one V.one :=
  fun h => (V.mem_succ _ _).mp h |>.elim (V.laws.empty_spec _)
    (fun e => V.laws.empty_spec _ (e ▸ (show V.mem V.empty V.one from (V.mem_succ _ _).mpr (.inr rfl))))

theorem real_bit (h : V.mem b V.omega) : V.mem (V.singleton b) (C V) := by
  apply (V.laws.power_spec _ _).mpr
  intro i m
  have e : i = b := ((V.laws.pair_spec _ _ _).mp m).elim id id
  exact e.symm ▸ h

/-- This map is used to synthesize an unrestricted stem before any
commitments. It is never used as a first generic assignment. -/
theorem bit_function (V : ZFCModel.{0}) (b : V.obj) :
    ∃ f, V.Map f (C V) (C V) ∧ ∀ x, V.mem x (C V) →
      (V.mem V.empty (V.app f x) ↔ V.mem b x) := by
  obtain ⟨r,w⟩ := V.relate (C V) (C V) (push b (push V.empty (V.env V.one)))
    (fun s => (V.mem (s 2) (s 0) ∧ s 1 = s 4) ∨ (¬ V.mem (s 2) (s 0) ∧ s 1 = s 3))
    (by int16410)
  change V.Rel (C V) (C V) r (fun x y => (V.mem b x ∧ y = V.one) ∨ (¬ V.mem b x ∧ y = V.empty)) at w
  have zero : V.mem V.empty V.one := (V.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨f,m,s⟩ := select w (by
    intro x _
    by_cases e : V.mem b x
    · exact ⟨_,(V.laws.power_spec _ _).mpr (V.omega_ord.1 _ (one_nat V)),.inl ⟨e,rfl⟩⟩
    exact ⟨_,zero_real V,.inr ⟨e,rfl⟩⟩)
  refine ⟨_,m,?_⟩
  intro x hx
  rcases s x hx with ⟨a,e⟩|⟨a,e⟩
  · rw [e]
    exact iff_of_true zero a
  rw [e]
  exact iff_of_false (V.laws.empty_spec _) a

theorem bit_stem (W : Stock V) (h : V.mem b V.omega) :
    ∃ s, PairOK W s V.empty ∧ Span V V.omega (C V) s (V.succ V.one) ∧
      ∀ x, (x = V.empty ∨ x = V.singleton b) →
        ∀ v, Out V V.omega (C V) s V.one x v → (V.mem V.empty v ↔ V.mem b x) := by
  let B := V.adjoin (V.adjoin V.empty V.empty) (V.singleton b)
  have low (x) : V.mem x B ↔ x = V.empty ∨ x = V.singleton b := by
    simp [B,V.adjoin_iff,V.laws.empty_spec]
  have sub : V.sub B (C V) := by
    intro x m
    rcases (low _).mp m with rfl|rfl
    · exact zero_real V
    exact real_bit h
  have hand := (W.handsets B).mpr ⟨sub,finite_add (finite_add (empty_finite V))⟩
  obtain ⟨f,m,r⟩ := bit_function V b
  have init : Span V V.omega (C V) V.empty V.empty :=
    ⟨fun _ e => (V.laws.empty_spec _ e).elim,fun _ _ _ _ _ _ _ _ t => (V.laws.empty_spec _ t).elim⟩
  obtain ⟨t,a,c,_⟩ := append_term W m (empty_stock W).1 hand V.laws.infinity.1.1 init
  obtain ⟨s,v,w,q⟩ := append_term W m a hand (one_nat V) c
  refine ⟨s,⟨v,(empty_stock W).2.1,_,V.laws.infinity.1.2 _ (one_nat V),w⟩,w,?_⟩
  intro x k y o
  have b := (low _).mpr k
  obtain ⟨z,_,e,u⟩ := q.2.2 x b
  have na : ¬ Active V V.omega (C V) t V.one x := mt
    (active_span c (one_nat V)).mp (apart V)
  have l := u _ (one_nat V) na _ o.1 o V.empty ((V.mem_succ _ _).mpr (.inr rfl))
  rw [← map_at m e] at l
  exact l.symm.trans (r _ (sub _ b))
end Bits

end IU13B2.Dyadic.Fragment
