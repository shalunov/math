import IU1636Restriction

/-! Preservation of both powers by the actual full iteration.
The separation and counting argument adapts IU1635ContinuePower. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount Order Set
open ShelahActual IU1635 LockedRows EastonBV EastonBV.Name
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)
local notation "T" => Stage theta
local notation "R" => Record (Fin 2) lam

theorem iteration_cc (hp : lam ^ ℵ₀ = lam) (hc : IU1635.CC P lam) :
    IU1635.CC (Pair F e) lam := by
  intro S hs
  let X (d : R) := {r ∈ S | r.data = d}
  have h (d : R) : #(X d) ≤ lam := by
    let f (r : X d) := r.val.base
    have unique (r s : X d) (hr : SparseNames.Compatible (f r) (f s)) : r = s := by
      obtain ⟨w,hw,hs'⟩ := hr
      have he : r.val.data = s.val.data := r.property.2.trans s.property.2.symm
      apply Subtype.ext
      by_contra hn
      exact hs _ r.property.1 _ s.property.1 hn
        ⟨r.val.move hw,⟨hw,le_rfl⟩,⟨hs',he.le⟩⟩
    have inj : Function.Injective f := fun r s h => unique r s ⟨f r,le_rfl,h.le⟩
    have hb := hc (range f) (by
      rintro _ ⟨r,rfl⟩ _ ⟨s,rfl⟩ hn hr
      exact hn (congrArg f (unique r s hr)))
    rw [mk_range_eq _ inj] at hb
    exact lt_succ_iff.mp hb
  refine lt_succ_iff.mpr ((mk_le_mk_of_subset ?_).trans
    (union_bound uncountable_lam.le (Record.size uncountable_lam.le hp) h))
  exact fun r hr => mem_iUnion.mpr ⟨r.data,hr,rfl⟩

theorem iteration_size (hp : lam ^ ℵ₀ = lam) (hs : #P ≤ theta) :
    #(Pair F e) ≤ theta := by
  let f (p : Pair F e) := (p.base,p.data)
  have hf : Function.Injective f := by
    rintro ⟨p,d,_,_,_⟩ ⟨q,c,_,_,_⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  exact (mk_le_of_injective hf).trans (prod_bound (aleph0_le_aleph _) hs
    ((Record.size uncountable_lam.le hp).trans lam_lt_theta.le))

theorem separated {κ : Cardinal.{0}} (hp : FinalPower B κ theta) :
    ∃ W : T → Stage κ → B, ∀ i j, i < j → sameBits P (W j) (W i) = ⊥ := by
  classical
  have step (j : T) (past : ∀ i : T, i < j → Stage κ → B) :
      ∃ w, ∀ i (h : i < j), sameBits P w (past i h) = ⊥ := by
    obtain ⟨a⟩ := Cardinal.eq.mp (mk_ord_toType #(Iio j))
    obtain ⟨w,hw⟩ := hp.2 _ (stage_initial_small j)
      (fun z => past (a z).val (a z).property)
    refine ⟨w, fun i h => ?_⟩
    obtain ⟨z,hz⟩ := a.surjective ⟨i,h⟩
    exact (congrArg (fun r : Iio j => sameBits P w (past r.val r.property)) hz).symm.trans (hw z)
  let W := wellFounded_lt.fix (fun j past => (step j past).choose)
  refine ⟨W,fun i j h => ?_⟩
  rw [show W j = (step j (fun k _ => W k)).choose from WellFounded.fix_eq _ _ _]
  exact (step j (fun k _ => W k)).choose_spec i h

theorem reflect (s : Pair F e) (a b : B)
    (h : condition s ⊓ pull F e a ≤ pull F e b) : condition s.base ⊓ a ≤ b := by
  refine dense_le fun p hp => ?_
  obtain ⟨q,hq,hqs⟩ := refine_principal (hp.trans inf_le_left)
  have hm : s.move hqs ≤ s := ⟨hqs,le_rfl⟩
  exact ⟨q,hq,(pull_iff (s.move hqs) b).mp ((le_inf (condition_mono hm)
    ((pull_iff _ _).mpr ((condition_mono hq).trans (hp.trans inf_le_right)))).trans h)⟩

theorem lift_power (h : Hyp lam theta nu) (hs : #(Pair F e) ≤ theta)
    (hc : IU1635.CC (Pair F e) lam) {κ : Cardinal.{0}} (hk : κ ≤ lam)
    (hp : FinalPower B κ theta) : FinalPower D κ theta := by
  classical
  refine ⟨power_upper h hs hc hk,?_⟩
  intro μ hm H
  obtain ⟨W,hw⟩ := separated hp
  let Y (i : T) (x : Stage κ) := pull F e (W i x)
  let X (j : Stage μ) (i : T) := sameBits (Pair F e) (Y i) (H j)
  have hd (j : Stage μ) (i k : T) (hi : i < k) : Disjoint (X j i) (X j k) := by
    apply disjoint_iff_inf_le.mpr
    intro s hs
    have hs' : condition s ≤ X j i ⊓ X j k := (condition_le_iff _ _).mpr hs
    apply (no_bottom s.base _).elim
    rw [← hw i k hi]
    refine le_iInf fun x => (equivBool_context ..).mpr ?_
    have ei := (equivBool_context ..).mp (show condition s ≤ biimp (Y i x) (H j x) from
      hs'.trans (inf_le_left.trans (iInf_le _ x)))
    have ek := (equivBool_context ..).mp (show condition s ≤ biimp (Y k x) (H j x) from
      hs'.trans (inf_le_right.trans (iInf_le _ x)))
    exact le_antisymm (le_inf inf_le_left (reflect s _ _ ((ek.trans ei.symm).trans_le inf_le_right)))
      (le_inf inf_le_left (reflect s _ _ ((ei.trans ek.symm).trans_le inf_le_right)))
  let S (j : Stage μ) := {i : T | X j i ≠ ⊥}
  have hs (j : Stage μ) : #(S j) ≤ lam := by
    let f (i : S j) := X j i.val
    have hdis {i k : S j} (ne : i ≠ k) : Disjoint (f i) (f k) :=
      (lt_or_gt_of_ne ne).elim (fun hv => hd _ _ _ hv) (fun hv => (hd _ _ _ hv).symm)
    have hinj : Function.Injective f := by
      intro i k he
      by_contra hn
      have hdd := hdis hn
      rw [← he, disjoint_self] at hdd
      exact i.property hdd
    have heq := mk_range_eq_of_injective hinj
    simp only [Cardinal.lift_id] at heq
    rw [← heq]
    apply lt_succ_iff.mp
    apply ro_cc hc
    · rintro ⟨i,hi⟩
      exact i.property hi
    · rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ ne
      exact hdis (fun e => ne (congrArg _ e))
  have hsm : #(⋃ j, S j) < theta := (union_bound (h.omega.trans (le_max_right μ _))
    ((mk_ord_toType _).trans_le (le_max_left _ _)) (fun j => (hs j).trans
      (le_max_right _ _))).trans_lt (max_lt hm h.large)
  obtain ⟨i,hi⟩ := fresh (hsm.trans_eq (mk_ord_toType _).symm)
  exact ⟨Y i,fun j => Classical.byContradiction fun ne => hi (mem_iUnion.mpr ⟨j,ne⟩)⟩

end IU.Model1636.Steps
