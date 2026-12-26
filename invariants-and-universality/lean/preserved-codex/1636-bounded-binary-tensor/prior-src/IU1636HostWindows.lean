import IU1636Successive
import Test1645

/-! Simultaneous closure of partial Boolean witness searches in the
actual final extension. Closure and fusion take place in the first
order. The second stage may add countable sequences. -/
noncomputable section
namespace IU.Model1636.Hosts
open Steps Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount Order Set
open EastonBV EastonBV.Name IU.Root.Ch17.JointGroups LockedRows
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)
local notation "V" => Stage lam

theorem pick {A J : Type} [CompleteBooleanAlgebra A] {p : A}
    {f : J → A} (hp : ⊥ < p) (h : p ≤ ⨆ i, f i) :
    ∃ q : A, ⊥ < q ∧ q ≤ p ∧ ∃ i, q ≤ f i := by
  by_contra! hn
  apply hp.not_ge
  refine (le_inf le_rfl h).trans ?_
  rw [inf_iSup_eq]
  exact iSup_le fun i => (by by_contra hbad; exact hn _ (lt_iff_le_not_ge.mpr ⟨bot_le,hbad⟩) inf_le_left i inf_le_right)

def cutoff (v : V → D) (z : V) : B :=
  push ((⨆ i, v i) ⇨ ⨆ i : Iic z, v i.val)

theorem cutoff_mono (v : V → D) : Monotone (cutoff v) := by
  intro x y h
  apply adjoint.mp
  refine (show pull F e (cutoff v x) ≤ _ from adjoint.mpr (le_refl (cutoff v x))).trans ?_
  exact himp_le_himp le_rfl (iSup_le fun i => le_iSup_of_le ⟨i.val,i.property.trans h⟩ le_rfl)

theorem cutoff_total (hc : SparseSpectrum.ClosedBelow nu P) (v : V → D) :
    (⨆ z, cutoff v z) = ⊤ := by
  let : Nonempty V := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (ne_of_gt (bot_lt_iff_ne_bot.mpr uncountable_lam.ne_bot)))
  apply top_unique
  refine dense_le fun p _ => ?_
  let a := ⨆ i, v i
  have hh : (⨆ i, v i ⊔ aᶜ) = ⊤ := by rw [← iSup_sup, sup_compl_eq_top]
  obtain ⟨q,hq,z,hz⟩ := window regular_lam uncountable_lam hc p _ hh id
  refine ⟨q,hq,le_iSup_of_le z (adjoint.mp (le_himp_iff.mpr ?_))⟩
  refine (inf_le_inf_right _ hz).trans ?_
  rw [iSup_inf_eq]
  refine iSup_le fun i => le_iSup_of_le ⟨i.val,i.property⟩ ?_
  rw [inf_sup_right]
  exact sup_le inf_le_left ((compl_inf_eq_bot (a := a)).le.trans bot_le)

variable {J : Type} {d : J → V} {v : J → V → D}

def sealedSet (d : J → V) (c : J → V → B) (z : V) : B :=
  ⨅ j : {j // d j < z}, ⨆ b : Iio z, c j.val b.val

theorem sealed_club (c : J → V → B) (hm : ∀ j, Monotone (c j))
    (ht : ∀ j, (⨆ z, c j z) = ⊤) (hc : SparseSpectrum.ClosedBelow nu P)
    (hp : Protects P V nu) (hs : ∀ x, #{j // d j ≤ x} ≤ nu) :
    clubValue (P := P) (sealedSet d c) = ⊤ := by
  let : NoMaxOrder V := Cardinal.noMaxOrder uncountable_lam.le
  refine top_unique (le_inf (le_iInf fun a => ?_) (le_iInf fun z => ?_))
  · refine dense_le fun p _ => ?_
    let W (x y : P × V) := ∀ j, d j ≤ x.2 → condition y.1 ≤ c j y.2
    have hw (x : P × V) : ∃ y : P × V, y.1 ≤ x.1 ∧ x.2 < y.2 ∧ W x y := by
      obtain ⟨q,hq,b,hb⟩ := joint_witness_bound hp (hs x.2)
        (fun i => c i.val) x.1 (fun i => ht i.val)
      obtain ⟨z,hz⟩ := exists_gt (max x.2 b)
      refine ⟨(q,z),hq,(le_max_left _ _).trans_lt hz,fun j hj => ?_⟩
      exact (hb ⟨j,hj⟩).trans (iSup_le fun i =>
        hm j (i.property.trans ((le_max_right _ _).trans hz.le)))
    obtain ⟨q,hq,z,haz,_,s,hh,hl⟩ := actual_omega_cut_fusion aleph0_lt_aleph_one
      (uncountable_lam.trans_eq (stage_cof regular_lam).symm) hc W hw p a
    refine ⟨q,hq,le_iSup_of_le ⟨z,haz⟩ (le_iInf fun j => ?_)⟩
    obtain ⟨n,hn⟩ := hl (d j.val) j.property
    exact le_iSup_of_le ⟨(s (n+1)).2,(hh (n+1)).2.1⟩ ((condition_mono (hh (n+1)).1).trans
      ((hh n).2.2 j.val (hn n le_rfl).le))
  · rw [top_le_iff,himp_eq_top_iff]
    refine le_iInf fun j => (iInf_le _ ⟨d j.val,j.property⟩).trans (iSup_le fun y => ?_)
    have hy : sealedSet d c y.val ≤ ⨆ b : Iio y.val, c j.val b.val :=
      iInf_le (fun t : {t // d t < y.val} => ⨆ b : Iio y.val, c t.val b.val)
        ⟨j.val,y.property.1⟩
    change sealedSet d c y.val ≤ ⨆ b : Iio z.val, c j.val b.val
    exact hy.trans (iSup_le fun b => le_iSup_of_le
      ⟨b.val,(show b.val < y.val from b.property).trans y.property.2⟩ le_rfl)

abbrev Ladder := IntervalLadderSystem lam nu

def Reflects {A : Type} [CompleteBooleanAlgebra A] (p : A) (d : J → V) (v : J → V → A) (z : V) : Prop :=
  ∀ j, d j < z → p ⊓ (⨆ i, v j i) ≤ ⨆ i : Iio z, v j i.val

theorem sealed_ladder {L : Ladder} (hc : SparseSpectrum.ClosedBelow nu P)
    (hp : Protects P V nu) (hg : GuessTruth B L) (hs : ∀ x, #{j // d j ≤ x} ≤ nu)
    (v : J → V → D) {p : D} (h : ⊥ < p) :
    ∃ q : D, ⊥ < q ∧ q ≤ p ∧ ∃ i, ∀ ξ, Reflects q d v (L.ladder i ξ) := by
  let w := sealedSet d (fun j => cutoff (v j))
  let W : Name B := .sup V (fun z => check (ordLabel lam.ord z)) w
  have he : (fun z => mem (check (ordLabel lam.ord z)) W) = w :=
    funext (ground_indicator_read _ (ordLabel_inj _) w)
  have h1 : clubTruth w ≤ ⨆ i, ⨅ j, w (L.ladder i j) := by rw [← he]; exact hg W
  have ht : (⨆ i, ⨅ j, w (L.ladder i j)) = ⊤ :=
    top_unique ((sealed_club (fun j => cutoff (v j)) (fun _ => cutoff_mono _) (fun _ => cutoff_total hc _) hc hp hs).ge.trans h1)
  have hu : (⨆ i, ⨅ j, pull F e (w (L.ladder i j))) = ⊤ := by
    simp only [← pull_iInf,← pull_iSup,ht,pull_top]
  obtain ⟨q,hq,hqp,i,hi⟩ := pick h (le_top.trans_eq hu.symm)
  refine ⟨q,hq,hqp,i,fun ξ j hj => le_himp_iff.mp ?_⟩
  have hle : w (L.ladder i ξ) ≤ ⨆ b : Iio (L.ladder i ξ), cutoff (v j) b.val :=
    iInf_le (fun t : {t // d t < L.ladder i ξ} =>
      ⨆ b : Iio (L.ladder i ξ), cutoff (v t.val) b.val) ⟨j,hj⟩
  have hh := (hi.trans (iInf_le _ ξ)).trans (pull_order.mpr hle)
  rw [pull_iSup] at hh
  refine hh.trans (iSup_le fun b => le_trans (adjoint.mpr (le_refl (cutoff (v j) b.val))) ?_)
  exact himp_le_himp le_rfl (iSup_le fun t => le_iSup_of_le
    ⟨t.val,(show t.val ≤ b.val from t.property).trans_lt b.property⟩ le_rfl)

end IU.Model1636.Hosts
