import IU1077FiniteConjugacy
set_option autoImplicit false
open scoped Classical
namespace IU1077.Tower
noncomputable section
open Subgroup
variable {G : Type} [Group G] (A : Tower G)

def alphabet (W : Alphabet G) (n : ℕ) : Alphabet (A.Stage n) :=
  W.project (A.atStage n) (QuotientGroup.mk'_surjective _)

/-- At the next step this subgroup is neither carried by an old finite
subgroup (even allowing conjugation) nor contained in a cyclic subgroup
given by any prime-power relation w^p with p prime. -/
def NewComposite (n : ℕ) (K : Subgroup (A.Stage (n+1))) : Prop :=
  Finite K ∧ ¬ Nat.Prime (Nat.card K) ∧
    (∀ (T : Subgroup (A.Stage n)), Finite T → ∀ x : A.Stage (n+1),
      ¬ K ≤ (T.map (A.push (Nat.le_succ n))).map (MulAut.conj x).toMonoidHom) ∧
    (∀ (w : A.Stage (n+1)) (p : ℕ), Nat.Prime p → w^p = 1 → ¬ K ≤ zpowers w)

theorem first_large {d k b : ℕ} (hd : 1 < d) (hb : d ≤ b)
    (hstart : ∀ T : Subgroup (A.Stage k), Finite T → Nat.card T ≤ b)
    (hlate : ∃ m ≥ k, ∃ T : Subgroup (A.Stage m), Finite T ∧ b < Nat.card T ∧ d ∣ Nat.card T) :
    ∃ n ≥ k, ∃ K : Subgroup (A.Stage (n+1)), A.NewComposite n K ∧
      b < Nat.card K ∧ d ∣ Nat.card K := by
  let large (m : ℕ) := ∃ T : Subgroup (A.Stage m), Finite T ∧ b < Nat.card T ∧ d ∣ Nat.card T
  have hm : ∃ m, k ≤ m ∧ large m ∧ ∀ l < m, k ≤ l → ¬large l :=
    ⟨Nat.find hlate,(Nat.find_spec hlate).1,(Nat.find_spec hlate).2,
      fun l hl hkl h => Nat.find_min hlate hl ⟨hkl,h⟩⟩
  obtain ⟨m,hm,hT,hmin⟩ := hm
  have hk : k < m := by
    apply lt_of_le_of_ne hm
    intro he
    rw [← he] at hT
    obtain ⟨U,hu,hlt,_⟩ := hT
    exact (not_lt_of_ge (hstart U hu)) hlt
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨T,hf,hs,hdiv⟩ := hT
    refine ⟨n,by omega,T,⟨hf,?_,?_,?_⟩,hs,hdiv⟩
    · intro hp
      rcases (Nat.dvd_prime hp).mp hdiv with h|h <;> omega
    · intro U hu x hle
      have ht : Nat.card T ∣ Nat.card U :=
        (card_dvd_of_le hle).trans (((U.map _).card_map_dvd _).trans (U.card_map_dvd _))
      exact hmin n (by omega) (by omega) ⟨U,hu,(hs.trans_le (Nat.le_of_dvd Nat.card_pos ht)),
        (hdiv.trans ht)⟩
    intro w p hp he hle
    have ht := card_dvd_of_le hle
    rw [Nat.card_zpowers] at ht
    have htp := ht.trans (orderOf_dvd_of_pow_eq_one he)
    rcases (Nat.dvd_prime hp).mp (hdiv.trans htp) with h|h
    · omega
    have := Nat.le_of_dvd hp.pos htp
    omega

/-- If a proper locally finite subgroup of the limit is infinite, then
after *every* hyperbolic stage there is a genuinely new finite subgroup
of composite order, exceeding any prescribed size. The divisor d is
independent of the starting stage, the alphabet and the threshold. -/
theorem large_births
    (hl : ∀ K : Subgroup A.Limit, K.FG → K ≠ ⊤ → Finite K)
    (hbad : ¬ QuasiFinite A.Limit) :
    ∃ d : ℕ, 1 < d ∧ ∀ (W : Alphabet G) (k δ b : ℕ), (A.alphabet W k).FourPoint δ →
      ∃ n ≥ k, ∃ K : Subgroup (A.Stage (n+1)), A.NewComposite n K ∧
        b < Nat.card K ∧ d ∣ Nat.card K := by
  unfold QuasiFinite at hbad
  push Not at hbad
  obtain ⟨P,hp,hi⟩ := hbad
  have hin : Infinite P := hi
  have hne : P ≠ ⊥ := by
    intro he
    exact hi.not_finite (by rw [he]; infer_instance)
  obtain ⟨⟨y,hy⟩,hne⟩ := ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective A.total y
  let d := orderOf (A.toLimit g)
  have hdvd (n : ℕ) (T : Subgroup (A.Stage n)) (ht : A.atStage n g ∈ T) :
      d ∣ Nat.card T := (orderOf_map_dvd (A.finish n) (A.atStage n g)).trans
        (T.orderOf_dvd_natCard ht)
  have hd : 1 < d := by
    obtain ⟨m,hm⟩ := A.unbounded_finite hl P hp hin g hy 1
    obtain ⟨T,_,ht,hs⟩ := hm m le_rfl
    have h₁ : 0 < d := Nat.pos_of_dvd_of_pos (hdvd m T ht) hs
    have h₂ : d ≠ 1 := fun he => hne (Subtype.ext (orderOf_eq_one_iff.mp he))
    omega
  refine ⟨d,hd,?_⟩
  intro W k δ b hh
  let B := max (max d b) (Nat.card ((A.alphabet W k).ball (4*δ+1)))
  have hB : d ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₀ (T : Subgroup (A.Stage k)) (ht : Finite T) : Nat.card T ≤ B :=
    ((A.alphabet W k).finite_bound hh T).trans (le_max_right _ _)
  obtain ⟨m,hm⟩ := A.unbounded_finite hl P hp hin g hy (B+1)
  obtain ⟨T,hf,ht,hgt⟩ := hm (max m k) (le_max_left _ _)
  obtain ⟨n,hn,K,hK,hs,hdiv⟩ := A.first_large hd hB h₀
    ⟨max m k,le_max_right _ _,T,hf,hgt,hdvd _ T ht⟩
  exact ⟨n,hn,K,hK,lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hs,hdiv⟩

end
end IU1077.Tower
