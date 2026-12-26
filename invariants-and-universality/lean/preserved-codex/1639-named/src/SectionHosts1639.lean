import LastGraph1639

/-! The bounded-stage group on the original named identities, for all
groups of sections of new multiplication graphs. Includes the abelian
case with no decoder assumption. These are ordinary embeddings. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    {V : ℕ → B} {p : B}

namespace Fiber
variable (K : Fiber κ B)

theorem eq_iff (x y : K.Point) : K.p ≤ K.congruence.eq x y ↔ x = y := by
  constructor
  · intro h
    exact Point.ext fun i => K.transports ((x.small i).trans h) le_rfl
  · rintro rfl
    exact K.identical x

theorem decided_iff (hm : K.p ≤ modelTest V K.A) : GroupModels (decided K.p V) K.Point :=
  fun e he v => (K.eq_iff _ _).mp ((le_inf le_rfl he).trans (K.models hm e v))

theorem two (h : K.p ≤ modelTest (twoCode _) K.A) : ClassTwo K.Point := by
  intro x y z
  let v : ℕ → K.Point := fun n => if n = 0 then y else if n = 1 then z else x
  have he : wordTwo ∈ decided K.p (twoCode B) := le_top.trans (bit_pos rfl).ge
  have hh := K.decided_iff h wordTwo he v
  rw [eval_two] at hh
  exact (commutatorElement_eq_one_iff_commute.mp
    (show ⁅⁅y,z⁆,x⁆ = 1 from hh)).symm

theorem commutes (hm : K.p ≤ modelTest V K.A)
    (ha : K.p ⊓ nonabelian κ V = ⊥) (x y : K.Point) : ⁅x,y⁆ = 1 := by
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply (K.eq_iff _ _).mp
  refine x.decide le_rfl fun i _ hs hi => y.decide hs fun j s ht hj =>
    (K.commute (ht.trans hi) hj).mp ?_
  have hp := ht.trans hs
  by_contra hn
  have he := positive_difference hn
  have hf : s ⊓ (central K.A i j)ᶜ ≤ nonabelian κ V := by
    refine le_iSup_of_le K.A (le_inf (inf_le_left.trans (hp.trans hm)) ?_)
    exact le_iSup_of_le i (le_iSup_of_le j (le_inf (inf_le_left.trans
      (le_inf ((ht.trans hi).trans (x.typed i)) (hj.trans (y.typed j)))) inf_le_right))
  exact he.not_ge ((le_inf (inf_le_left.trans hp) hf).trans_eq ha)

theorem bounded (h : #(IU1632.Index B (Slot κ)) ≤ κ) : #K.Point ≤ κ :=
  (mk_le_of_injective K.name_injective).trans h

end Fiber

/-- Once the exponents have stabilized, all laws active on the piece
already hold in the section group of an arbitrary class-two guest. -/
theorem active_sections (K : Fiber κ B) (hm : K.p ≤ modelTest V K.A)
    (ht : ClassTwo K.Point)
    (hs : ∀ r : B, ⊥ < r → r ≤ K.p →
      GroupLaws.m (decided r V) = GroupLaws.m (decided K.p V) ∧
      GroupLaws.n (decided r V) = GroupLaws.n (decided K.p V)) :
    GroupModels (active K.p V) K.Point := by
  intro e he
  obtain ⟨a,b⟩ := hs _ (bot_lt_iff_ne_bot.mpr he) inf_le_left
  have h : GroupModels (decided (K.p ⊓ V (equationCode e)) V) K.Point := by
    apply (GroupLaws.models_iff _ ht).mpr
    rw [a,b]
    exact (GroupLaws.models_iff _ ht).mp (K.decided_iff hm)
  exact h e inf_le_right

def StablePair (p : B) (V : ℕ → B) : Prop :=
  ∀ r : B, ⊥ < r → r ≤ p →
    GroupLaws.m (decided r V) = GroupLaws.m (decided p V) ∧
    GroupLaws.n (decided r V) = GroupLaws.n (decided p V)

theorem StablePair.restrict (hs : StablePair p V) {r : B} (hr : ⊥ < r)
    (hp : r ≤ p) : StablePair r V := by
  intro s h hsr
  have h₁ := hs r hr hp
  have h₂ := hs s h (hsr.trans hp)
  exact ⟨h₂.1.trans h₁.1.symm,h₂.2.trans h₁.2.symm⟩

theorem stage_sections (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) (i : Stage κ)
    (W : ℕ → AddStage i) (p : AddStage i) (hp : ⊥ < p) :
    ∃ q : AddStage i, ⊥ < q ∧ q ≤ p ∧
      ∃ (H : Type u) (_ : Group H) (s : H ↪ Slot κ),
        ClassTwo H ∧ checkedLaws q W s ∧ checkedLaws (addStageMap i q) (addStageMap i ∘ W) s ∧
        ∀ K : Fiber κ (AddStage i), ⊥ < K.p → K.p ≤ q →
          K.p ≤ modelTest W K.A → K.p ≤ modelTest (twoCode _) K.A →
          ∃ f : K.Point →* H, Function.Injective f := by
  let : Nontrivial (AddStage i) := stage_nontrivial i
  have hc := (stage_decoder (B := AddStage i) hk h (stage_density hk i) (stage_ccc i)).1.count
  obtain ⟨r,hr,hrp,hst⟩ := stable_exponents W p hp
  obtain ⟨q,hq,hqr,H,inst,s,ht,hm,hu,hcvr⟩ := stage_ground_host hk h i W r hr
  refine ⟨q,hq,hqr.trans hrp,H,inst,s,ht,hm,hu,fun K hK hKq hM hT => ?_⟩
  let g := toOrdinalSlots (K.bounded hc.le)
  refine hcvr _ hK hKq _ g (K.two hT) ((lawsAt_relative _ _ _).mpr ?_)
  exact active_sections K hM (K.two hT) (StablePair.restrict hst hK (hKq.trans hqr))

theorem abelian_sections (hk : ℵ₀ ≤ κ) (V : ℕ → B) (p : B) (hp : ⊥ < p)
    (ha : p ⊓ nonabelian κ V = ⊥) :
    ∃ q : B, ⊥ < q ∧ q ≤ p ∧ ∃ (H : Type u) (_ : Group H) (s : H ↪ Slot κ),
      (∀ x y : H, ⁅x,y⁆ = 1) ∧ checkedLaws q V s ∧
      ∀ K : Fiber κ B, ⊥ < K.p → K.p ≤ q → K.p ≤ modelTest V K.A →
        ∀ S : Subgroup K.Point, #S ≤ κ → ∃ f : S →* H, Function.Injective f := by
  obtain ⟨q,hq,hqp,hst⟩ := stable_exponents V p hp
  let E := decided q V
  obtain ⟨H,inst,hH,hL,hcov⟩ := GroupHost.abelian hk (GroupLaws.m E)
  have commH (x y : H) : ⁅x,y⁆ = 1 :=
    (pow_one _).symm.trans ((GroupLaws.derived_iff hL.1 1).mp hL.2.2 x y)
  refine ⟨q,hq,hqp,H,inst,toOrdinalSlots hH,commH,(lawsAt_relative _ _ _).mpr ?_,?_⟩
  · intro e he
    have hh : GroupModels (decided (q ⊓ V (equationCode e)) V) H := by
      apply (GroupLaws.pair_iff _ hL.1).mpr
      rw [(hst _ (bot_lt_iff_ne_bot.mpr he) inf_le_left).1]
      exact ⟨hL.2.1,fun x y => by rw [commH,one_pow]⟩
    exact hh e inf_le_right
  · intro K _ hK hM S hS
    have hc := K.commutes hM
      (bot_unique ((inf_le_inf_right _ (hK.trans hqp)).trans_eq ha))
    have hab (x y : S) : ⁅x,y⁆ = 1 := by
      apply S.subtype_injective
      rw [map_commutatorElement,map_one,hc]
    have ht : ClassTwo S := fun x y z => commutatorElement_eq_one_iff_commute.mp (hab x ⁅y,z⁆)
    have hE : GroupModels E S := by
      intro e he v
      apply S.subtype_injective
      rw [GroupWord.eval_map,GroupWord.eval_map]
      exact K.decided_iff hM e (hK.trans he) _
    exact hcov S hS ⟨ht,((GroupLaws.pair_iff E ht).mp hE).1,
      (GroupLaws.derived_iff ht 1).mpr (fun x y => by rw [hab,one_pow])⟩

end IU1639.NamedGroup
