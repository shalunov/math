import IntervalPatterns1639

/-! The omitted subsets of the full signed extension stay separated
under the left complete embedding. Each address can occur on only
κ disjoint nonzero pieces. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B Y : Type} [CompleteBooleanAlgebra B] {p q r : B}
variable {L : Ladder} {T : Test B Y}

variable {P Q X : Type} [Preorder P] [Preorder Q] {ψ : Cardinal.{0}}
abbrev Delta := (ℵ_ 3 : Cardinal.{0})

def Separated (B X : Type) [CompleteBooleanAlgebra B] (θ : Cardinal.{0}) : Prop :=
  ∃ v : Slot θ → X → B, ∀ i j, i ≠ j → finalSameBits (v i) (v j) = ⊥

theorem separated_mapped {D : Type} [CompleteBooleanAlgebra D]
    {θ : Cardinal.{0}} (e : CompleteLatticeHom B D) (h : Separated B X θ) :
    Separated D X θ := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun i x => e (v i x),fun i j hn => ?_⟩
  have he := congrArg e (hv i j hn)
  simpa only [finalSameBits,LockedRows.biimp,himp_eq,map_inf,map_sup,map_compl',map_iInf,map_bot]
    using he

theorem signed_branches (hp : IU1635.PowerEq P ψ Theta) :
    Separated (PosetRO P) (Slot ψ) Theta := by
  classical
  let I := Slot Theta
  let X := Slot ψ → PosetRO P
  have step (j : I) (g : ∀ i : I, i < j → X) :
      ∃ w : X, ∀ i (h : i < j), finalSameBits w (g i h) = ⊥ := by
    obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #(Set.Iio j))
    obtain ⟨x,hx⟩ := hp.2 _ (DeltaCount.stage_initial_small j)
      (fun t => g (e t).val (e t).property)
    refine ⟨x,fun i hi => ?_⟩
    obtain ⟨t,ht⟩ := e.surjective ⟨i,hi⟩
    exact (congrArg (fun r : Set.Iio j => finalSameBits x (g r.val r.property)) ht).symm.trans (hx t)
  let w : I → X := wellFounded_lt.fix fun j g => (step j g).choose
  have vanish (j i : I) (h : i < j) : finalSameBits (w j) (w i) = ⊥ := by
    have he : w j = (step j (fun k _ => w k)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step j _).choose_spec i h
  refine ⟨w,fun i j hn => ?_⟩
  rcases hn.lt_or_gt with h|h
  · exact (iInf_congr (fun x => inf_comm ((w i x) ⇨ (w j x))
      ((w j x) ⇨ (w i x)))).trans (vanish j i h)
  exact vanish i j h

theorem delta_lt : Delta < Theta := (Order.lt_succ _).trans_eq succ_three

theorem pattern_count {J : Type} {H : J → Type} (V : ∀ j, Test B (H j))
    (r : Reflects B L) (ht : Thin K B) (hs : Separated B Rung Theta)
    (h : ∀ s : Rung → B, ∃ j, ∃ p : B, ⊥ < p ∧ ∃ a, Pattern (V j) L s p a) :
    Theta ≤ #J := by
  obtain ⟨s,hs⟩ := hs
  choose j p hp a ha using fun i => h (s i)
  choose q hq hqp x y he using fun i => (V (j i)).sealing r (a i) (hp i)
  have hk := second_regular.{0}.aleph0_le
  have hd : ℵ₀ ≤ Delta := hk.trans second_lt_third.le
  have hv : #Tag ≤ Delta := (mk_ord_toType _).trans_le second_lt_third.le
  by_contra! hn
  have hj : #J ≤ Delta := Order.le_of_lt_succ (hn.trans_eq succ_three.symm)
  have hthin : Thin Delta B := fun A hh => (ht A hh).trans second_lt_third.le
  let f (i) := (j i,x i,y i)
  have hi := thin_fibers hd hthin f (IU1635.prod_bound hd hj (IU1635.prod_bound hd hv hv)) q hq
  apply delta_lt.not_ge
  refine (mk_ord_toType _).symm.trans_le (hi ?_)
  intro i k e hpos
  have h1 := Prod.mk.inj e
  have h2 := Prod.mk.inj h1.2
  have hk' : ∃ c, Pattern (V (j i)) L (s k) (q k) c ∧ (V (j i)).Seal L c (q k) (x i) (y i) := by
    rw [h1.1,h2.1,h2.2]
    exact ⟨a k,⟨fun _ _ _ h _ _ u v => (ha k).pair _ _ _ h _ _ (u.trans (hqp k)) v,
      fun _ _ _ _ h g l w _ z u => (ha k).excludes _ _ _ _ h g l w _ z (u.trans (hqp k))⟩,he k⟩
  obtain ⟨c,hc,hc'⟩ := hk'
  have hpat : Pattern (V (j i)) L (s i) (q i) (a i) :=
    ⟨fun _ _ _ h _ _ u v => (ha i).pair _ _ _ h _ _ (u.trans (hqp i)) v,
      fun _ _ _ _ h g l w _ z u => (ha i).excludes _ _ _ _ h g l w _ z (u.trans (hqp i))⟩
  by_contra hne
  exact hpos.not_ge ((same_branch hpat hc (he i) hc').trans_eq (hs i k hne))

end IU1639.NamedGroup.Successive
