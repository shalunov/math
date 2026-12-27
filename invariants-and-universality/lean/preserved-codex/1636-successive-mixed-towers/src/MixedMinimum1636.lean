import MixedAbsorb1636

/-! Exact exclusion of every intermediate value for the original
Boolean problems. The two cases are distinguished on each condition.
A short cover forces an entire tail of the constructed tower to consist
of single universal hosts. -/
noncomputable section
namespace IU.Model1636.Mixed
open Cardinal Order Set IU1631 IU1632 IU1645 EastonGround DeltaCount
variable {B : Type} [CompleteBooleanAlgebra B] {P : Problem B} {p : B}
  {H : T → P.Host}

def UniversalAt (P : Problem B) (p : B) (K : P.Host) : Prop :=
  P.host p K ∧ ∀ q : B, ⊥ < q → q ≤ p → ∀ G, P.guest q G →
    ∃ r : B, ⊥ < r ∧ r ≤ q ∧ P.fits r G K

theorem UniversalAt.cover {K : P.Host} (h : UniversalAt P p K) :
    P.Cover (1 : Cardinal).ord p := by
  obtain ⟨i⟩ : Nonempty (1 : Cardinal.{0}).ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne one_ne_zero)
  refine ⟨fun _ => K,fun _ => h.1,fun q hq hp G hg => ?_⟩
  obtain ⟨r,hr,hrq,hf⟩ := h.2 q hq hp G hg
  exact ⟨r,hr,hrq,i,hf⟩

namespace Absorbs
variable (a : Absorbs P H)
include a

theorem upper (p : B) : P.Cover theta.ord p := by
  refine ⟨H,fun i => a.host i p,fun q hq _ G hg => ?_⟩
  obtain ⟨z,hz⟩ := a.covers (J := Unit) (mk_le_aleph0.trans uncountable_lam.le)
    (fun _ => q) (fun _ => G) (fun _ => hg)
  obtain ⟨i,hi⟩ := (Cardinal.noMaxOrder regular.aleph0_le).exists_gt z
  exact ⟨q,hq,le_rfl,i,hz i hi ()⟩

theorem tail_of_short {τ : Ordinal.{0}} (ht : τ < theta.ord) (h : P.Cover τ p) :
    ∃ z : T, ∀ i : T, z < i → UniversalAt P p (H i) := by
  obtain ⟨K,hk,hf⟩ := h
  have hsize : #τ.ToType ≤ lam := lt_succ_iff.mp (((mk_toType _).trans_lt
    (lt_ord.mp ht)).trans_eq successor.symm)
  obtain ⟨z,hz⟩ := a.localize hsize p K hk
  refine ⟨z,fun i hi => ⟨a.host i p,fun q hq hqp G hg => ?_⟩⟩
  obtain ⟨r,hr,hrq,j,hfit⟩ := hf q hq hqp G hg
  exact ⟨r,hr,hrq,hz i hi j r (hrq.trans hqp) G (a.restrict hrq hg) hfit⟩

theorem minimum (hp : ⊥ < p) :
    (P.value p = ↑(1 : Cardinal.{0}) ∧ P.Cover (1 : Cardinal).ord p ∧
      ∃ z : T, ∀ i : T, z < i → UniversalAt P p (H i)) ∨
    (P.value p = ↑theta ∧ P.Cover theta.ord p ∧
      ∀ τ : Ordinal.{0}, τ < theta.ord → ¬ P.Cover τ p) := by
  have ex : ∃ c : Cardinal.{0}, P.Cover c.ord p := ⟨theta,a.upper p⟩
  have value (c : Cardinal.{0}) (hc : P.Cover c.ord p)
      (hl : ∀ τ : Ordinal.{0}, τ < c.ord → ¬ P.Cover τ p) : P.value p = ↑c := by
    unfold Problem.value IU1631.System.number
    rw [dite_eq_left ex]
    apply congrArg
    exact le_antisymm (csInf_le' (s := {d : Cardinal.{0} | P.Cover d.ord p}) hc)
      (le_csInf (s := {d : Cardinal.{0} | P.Cover d.ord p}) ex fun d hd =>
        le_of_not_gt fun h => hl _ (ord_lt_ord.mpr h) hd)
  by_cases h : ∃ τ : Ordinal.{0}, τ < theta.ord ∧ P.Cover τ p
  · obtain ⟨τ,ht,hc⟩ := h
    obtain ⟨z,hz⟩ := a.tail_of_short ht hc
    obtain ⟨i,hi⟩ := (Cardinal.noMaxOrder regular.aleph0_le).exists_gt z
    have hone := (hz i hi).cover
    refine Or.inl ⟨value _ hone ?_,hone,z,hz⟩
    rintro σ hs ⟨_,_,hf⟩
    obtain ⟨G,hg⟩ := a.exists_guest p
    obtain ⟨_,_,_,j,_⟩ := hf p hp le_rfl G hg
    have hz' : σ = 0 := by simpa using hs
    subst σ
    exact isEmptyElim j
  · have hl : ∀ τ : Ordinal.{0}, τ < theta.ord → ¬ P.Cover τ p :=
      fun τ ht hc => h ⟨τ,ht,hc⟩
    exact Or.inr ⟨value _ (a.upper p) hl,a.upper p,hl⟩

end Absorbs
end IU.Model1636.Mixed
