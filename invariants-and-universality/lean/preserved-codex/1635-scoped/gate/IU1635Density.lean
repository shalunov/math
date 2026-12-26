import IU1635Induct

/-! At ω, complete the largest occupied stage and recurse strictly
below it. For larger regular ν use short saturation. Both branches
read masks on the original chain in the actual prefix. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
namespace Script
variable (s : Script g)
open MixedSupport.Gate
variable {A : Set (Stage θ)}

theorem finite_last (I : Set T) (h : I.Finite) : I = ∅ ∨ ∃ m ∈ I, ∀ i ∈ I, i ≤ m := by
  induction I, h using Set.Finite.induction_on with
  | empty => exact Or.inl rfl
  | @insert a I _ _ ih =>
    right
    rcases ih with rfl|⟨m,hm,hi⟩
    · exact ⟨a,mem_insert _ _,fun _ h => (mem_insert_iff.mp h).elim (fun e => e.le) (fun e => e.elim)⟩
    · rcases le_total a m with ha|ha
      · exact ⟨m,mem_insert_of_mem _ hm,fun i h => (mem_insert_iff.mp h).elim
          (fun e => e.trans_le ha) (hi i)⟩
      · exact ⟨a,mem_insert _ _,fun i h => (mem_insert_iff.mp h).elim
          (fun e => e.le) (fun he => (hi i he).trans ha)⟩

theorem complete_segment (h : Hyp (succ ν) θ ν) (cap : Captures s.real)
    (ha : s.Amalgamation) (hA : IsLowerSet A)
    (ih : ∀ i ∈ A, s.CompleteAt (Iio i)) : s.CompleteAt A := by
  have hc := fun t ht => s.early_cc h ha t (ih t ht)
  by_cases ho : ℵ₀ < ν
  · exact s.complete_uncountable h cap hA hc ho
  intro p
  have hfin := lt_aleph0_iff_set_finite.mp (p.val.2.small.trans_le (le_of_not_gt ho))
  rcases finite_last _ (hfin.image Prod.fst) with h0|⟨m,hm,hmax⟩
  · refine ⟨p,le_rfl,?_⟩
    intro t x y z w hx
    have he : t ∈ Prod.fst '' p.val.2.entries := ⟨_,hx,rfl⟩
    rw [h0] at he
    exact he.elim
  have hmA : m ∈ A := by
    obtain ⟨u,hu,rfl⟩ := hm
    exact p.property.1 _ hu
  have hs : Iic m ⊆ A := fun _ hle => hA hle hmA
  let v : g.OrderAt (Iic m) := ⟨p.val,fun _ he => hmax _ (mem_image_of_mem _ he),p.property.2⟩
  obtain ⟨q,hq,hd⟩ := s.complete_old h cap (isLowerSet_Iic m) (fun t ht => hc t (hs ht))
    (p := v) ⟨v,fun _ _ => rfl⟩
  obtain ⟨w,hw,hw'⟩ := ih m hmA (MixedSupport.Gate.read g (isLowerSet_Iio m) q.val)
  obtain ⟨r,hr,he,hfixed⟩ := lift_unchanged g h.reg (isLowerSet_Iio m)
    Iio_subset_Iic_self q.val w hw
  subst w
  refine ⟨⟨r.val,fun _ hz => hs (r.property.1 _ hz),r.property.2⟩,hr.trans hq,?_⟩
  intro i x y z b hx hy
  change (i,.image x z) ∈ r.val.2.entries at hx
  change (i,.image y b) ∈ r.val.2.entries at hy
  rcases (show i ≤ m from r.property.1 _ hx).lt_or_eq with hi|hi
  · exact ready_mono s.real (hw' (t := i) (z := z) (w := b) ⟨hx,hi⟩ ⟨hy,hi⟩) le_rfl
      ⟨le_rfl,fun _ h => h.1⟩
  · subst i
    have moved (a : Atom) : (m,a) ∈ r.val.2.entries ↔ (m,a) ∈ v.val.2.entries :=
      (hfixed m (lt_irrefl m) a).trans (Set.ext_iff.mp
        (q.property m (fun _ h => h)) a)
    exact ready_mono s.real (hd ((moved _).mp hx) ((moved _).mp hy)) hr.1 hr.2

theorem density (h : Hyp (succ ν) θ ν) (cap : Captures s.real)
    (ha : s.Amalgamation) : s.DenseTwo := by
  have hf (i : T) : s.CompleteAt (Iio i) := by
    induction i using (wellFounded_lt (α := T)).induction with
    | h i ih => exact s.complete_segment h cap ha (isLowerSet_Iio i) ih
  intro p
  obtain ⟨r,hr,hs⟩ := s.complete_segment h cap ha (fun _ _ _ _ => trivial) (fun t _ => hf t) p
  obtain ⟨q,hq,_,he,ht⟩ := targets_dense h.reg r
  refine ⟨q,hq.trans hr,s.dTwo_of_ready q ?_ ht⟩
  intro t x y z w hx hy
  rw [he] at hx hy
  exact ready_mono s.real (hs hx hy) hq.1 hq.2

end Script
end Gates
end IU1635
