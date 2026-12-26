import Stages1633
import ActualSecondSignedDTwo

/-! Exact generic trace, computed in the regular-open completion of the
finite record forcing. All witnesses in a stage value may be truncated
to that stage. A valid code contributes precisely its principal open. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
open Cardinal IU1631 EastonGround
universe u

section Regular
variable {P : Type u} [Preorder P]

theorem positive (p : P) : condition p ≠ ⊥ :=
  fun h => roSet_bot p ((condition_le_iff _ _).mp h.le)

theorem exists_below {b : PosetRO P} (h : b ≠ ⊥) : ∃ p, condition p ≤ b := by
  by_contra! hn
  exact h (bot_unique fun p hp => (hn p ((condition_le_iff _ _).mpr hp)).elim)

theorem dense_le {b c : PosetRO P} (h : ∀ p, condition p ≤ b → ∃ q ≤ p, condition q ≤ c) :
    b ≤ c := by
  intro p hp
  apply (regularize_roSet _ _).mp
  intro q hq
  obtain ⟨r,hr,hc⟩ := h q ((condition_mono hq).trans ((condition_le_iff _ _).mpr hp))
  exact ⟨r,hr,(condition_le_iff _ _).mp hc⟩

theorem refine_principal {p r : P} (h : condition r ≤ condition p) : ∃ q ≤ r, q ≤ p :=
  (lower_mem_double _ _).mp ((condition_le_iff _ _).mp h) r le_rfl

def event (U : P → Prop) : PosetRO P := ⨆ p : {p // U p}, condition p.val

theorem event_intro {U : P → Prop} {p : P} (h : U p) : condition p ≤ event U :=
  le_iSup (fun q : {q // U q} => condition q.val) ⟨p,h⟩

theorem event_refine {U : P → Prop} {p : P} (h : condition p ≤ event U) :
    ∃ q ≤ p, ∃ t, U t ∧ q ≤ t := by
  obtain ⟨r,hr,t,ht⟩ := condition_choose h
  obtain ⟨q,hq,hqt⟩ := refine_principal ht
  exact ⟨q,hq.trans hr,t,t.property,hqt⟩
end Regular

namespace Cond
variable {I : Type u} {κ : Cardinal.{u}} {F : (I → Color κ) → Color κ}
  {e : Color κ → Option (Record I κ)}

abbrev Algebra (F : (I → Color κ) → Color κ) (e : Color κ → Option (Record I κ)) :=
  PosetRO (Cond F e)

variable (F e)
def real (a : Color κ) : RealName (Algebra F e) :=
  fun j => event fun p : Cond F e => ((a,j),true) ∈ p.data.bits

def value (n : ℕ) (a : Color κ) : Algebra F e :=
  event fun p : Cond F e => p.data.Before n ∧ Contains e p.data n a

def weight (n m : ℕ) (c : Cylinder I) : Algebra F e :=
  event fun p : Cond F e => (n,m,c) ∈ p.data.pos

def test (n : ℕ) : Test (Algebra F e) I :=
  fun x => ⨆ m, (openValue (weight F e n m) x)ᶜ

theorem test_fsigma (n : ℕ) : FSigma (test F e n) := ⟨weight F e n,fun _ => rfl⟩
variable {F e}

theorem val_intro {p : Cond F e} {n : ℕ} {a : Color κ} (h : Contains e p.data n a) :
    condition p ≤ value F e n a := by
  have hl : p ≤ p.cut n := p.data.le_cut n
  exact (condition_mono hl).trans
    (event_intro ⟨p.data.cut_before n,contains_cut h⟩)

theorem padded (F : (I → Color κ) → Color κ) (he : Function.Surjective e) (n : ℕ) :
    ∃ a, value F e n a = ⊥ := by
  obtain ⟨a,ha⟩ := he none
  refine ⟨a,bot_unique (iSup_le fun p => ?_)⟩
  obtain ⟨r,h,_,_⟩ := p.property.2
  cases ha.symm.trans h

theorem represented (he : Function.Surjective e) (p : Cond F e) :
    ∃ n a, value F e n a = condition p := by
  obtain ⟨n,hn⟩ := p.data.bounded
  obtain ⟨a,ha⟩ := he (some p.data)
  refine ⟨n,a,le_antisymm (iSup_le fun q => ?_) (val_intro ⟨p.data,ha,hn,le_rfl⟩)⟩
  obtain ⟨r,h,_,hl⟩ := q.property.2
  obtain rfl := Option.some.inj (ha.symm.trans h)
  exact condition_mono hl

theorem bit {p : Cond F e} {a : Color κ} {j : ℕ} {b : Bool}
    (h : ((a,j),b) ∈ p.data.bits) : condition p ≤ lit (real F e a j) b := by
  cases b with
  | true => exact event_intro h
  | false =>
    refine le_compl_iff_disjoint_right.mpr (disjoint_iSup_iff.mpr fun q =>
      condition_disjoint_of_incompatible ?_)
    rintro ⟨r,hr,hq⟩
    exact Bool.false_ne_true (r.func (a,j) _ _ ((more hr).1 h) ((more hq).1 q.property))

theorem lower (F : (I → Color κ) → Color κ) (e : Color κ → Option (Record I κ)) :
    Lower (Algebra F e) κ := by
  refine ⟨real F e,fun i j hij b hag => ?_⟩
  by_contra hne
  obtain ⟨p,hp⟩ := exists_below hne
  obtain ⟨q,hq,_,k,hi,hj⟩ := p.splitBits _ _ hij
  have hl : condition q ≤ b ⊓ real F e i k := le_inf ((condition_mono hq).trans hp) (bit hi)
  rw [hag k] at hl
  exact positive q (bot_unique ((le_inf (hl.trans inf_le_right)
    (show condition q ≤ (real F e j k)ᶜ from bit hj)).trans inf_compl_eq_bot.le))

theorem meets_hit {p : Cond F e} {t : I → Color κ} {c : Cylinder I}
    (h : Meets p.data.bits t c) : condition p ≤ hit c (fun i => real F e (t i)) :=
  le_iInf fun a => bit (h _ _ _ a.property)

theorem avoid_hit {p : Cond F e} {t : I → Color κ} {c : Cylinder I}
    (h : Avoid p.data.bits t c) (hh : condition p ≤ hit c (fun i => real F e (t i))) : False := by
  obtain ⟨i,j,b,hc,hb⟩ := h
  have hu : condition p ≤ lit (real F e (t i) j) b :=
    hh.trans (iInf_le _ (⟨(i,j,b),hc⟩ : c))
  have hv := bit (p := p) (a := t i) (j := j) (b := !b) hb
  apply positive p
  cases b
  · exact bot_unique ((le_inf hv hu).trans inf_compl_eq_bot.le)
  · exact bot_unique ((le_inf hu hv).trans inf_compl_eq_bot.le)

/-- A forbidden point misses the entire corresponding generic open set. -/
theorem excluded {p : Cond F e} {n m : ℕ} {t : I → Color κ}
    (ht : (n,m,t) ∈ p.data.neg) :
    condition p ≤ (openValue (weight F e n m) (fun i => real F e (t i)))ᶜ := by
  refine le_compl_iff_disjoint_right.mpr (disjoint_iSup_iff.mpr fun c =>
    disjoint_iff_inf_le.mpr (dense_le fun q hq => ?_))
  obtain ⟨r,hr,hrp⟩ := refine_principal (hq.trans inf_le_left)
  have hu := (condition_mono hr).trans (hq.trans inf_le_right)
  obtain ⟨s,hs,v,hv,hsv⟩ := event_refine (hu.trans inf_le_left)
  exact (avoid_hit (s.apart n m t c ((more (hs.trans hrp)).2.2 ht) ((more hsv).2.1 hv))
    ((condition_mono hs).trans (hu.trans inf_le_right))).elim

/-- The very same κ distinct reals are used for every stage, for every
ground tuple, including tuples with repetitions. -/
theorem trace (F : (I → Color κ) → Color κ) (e : Color κ → Option (Record I κ))
    (n : ℕ) (t : I → Color κ) :
    test F e n (fun i => real F e (t i)) = value F e n (F t) := by
  apply le_antisymm
  · refine iSup_le fun m => dense_le fun p hp => ?_
    by_cases h : (n,m,t) ∈ p.data.neg
    · exact ⟨p, le_rfl, val_intro (p.past n m t h)⟩
    obtain ⟨q,hq,c,hc,hm⟩ := p.cover n m t h
    have hopen : condition q ≤ openValue (weight F e n m) (fun i => real F e (t i)) :=
      le_iSup_of_le c (le_inf (event_intro hc) (meets_hit hm))
    exact (positive q (bot_unique
      ((le_inf hopen ((condition_mono hq).trans hp)).trans inf_compl_eq_bot.le))).elim
  · refine dense_le fun p hp => ?_
    obtain ⟨q,hq,r,hr,hqr⟩ := event_refine hp
    obtain ⟨s,hs,m,hm⟩ := q.exclude n t (hr.2.mono (more hqr))
    exact ⟨s,hs.trans hq,le_iSup_of_le m (excluded hm)⟩

end Cond
end IU1633
end

#print axioms IU1633.Cond.lower
#print axioms IU1633.Cond.represented
#print axioms IU1633.Cond.trace
