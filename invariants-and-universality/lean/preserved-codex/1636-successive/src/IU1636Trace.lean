import IU1636Projection

/-! Generic trace on the full iteration. The bit and cylinder arguments
adapt IU1633.Cond (Trace1633). A code denotes a record event and is
localized to its first-stage decision. -/
noncomputable section
namespace IU.Model1636.Steps.Pair
open Cardinal EastonGround IU1631 IU1632 IU1633
open IU1633.Cond (Meets)
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "D" => PosetRO (Pair F e)
variable (F e)
def real (a : Labels) : RealName (PosetRO (Pair F e)) :=
  fun j => event fun p : Pair F e => ((a,j),true) ∈ p.data.bits

def value (n : ℕ) (a : Labels) : PosetRO (Pair F e) :=
  event fun p : Pair F e => Contains e p.data n a

def weight (n m : ℕ) (c : Cylinder (Fin 2)) : PosetRO (Pair F e) :=
  event fun p : Pair F e => (n,m,c) ∈ p.data.pos

def test (n : ℕ) : Test (PosetRO (Pair F e)) (Fin 2) :=
  fun x => ⨆ m, (openValue (weight F e n m) x)ᶜ

theorem test_fsigma (n : ℕ) : FSigma (test F e n) := ⟨weight F e n,fun _ => rfl⟩
variable {F e}

theorem val_intro {p : Pair F e} {n : ℕ} {a : Labels} (h : Contains e p.data n a) :
    condition p ≤ value F e n a := event_intro h

theorem padded (F : Table P) (he : Function.Surjective e) (n : ℕ) :
    ∃ a, value F e n a = ⊥ := by
  obtain ⟨a,ha⟩ := he none
  refine ⟨a,bot_unique (iSup_le fun p => ?_)⟩
  obtain ⟨r,h,_,_⟩ := p.property
  cases ha.symm.trans h

theorem bit {p : Pair F e} {a : Labels} {j : ℕ} {b : Bool}
    (h : ((a,j),b) ∈ p.data.bits) : condition p ≤ lit (real F e a j) b := by
  cases b with
  | true => exact event_intro h
  | false =>
    refine le_compl_iff_disjoint_right.mpr (disjoint_iSup_iff.mpr fun q =>
      condition_disjoint_of_incompatible ?_)
    rintro ⟨r,hr,hq⟩
    exact Bool.false_ne_true (r.func (a,j) _ _ ((more hr).1 h) ((more hq).1 q.property))

theorem lower (F : Table P) (e : Labels → Option (Record (Fin 2) lam)) :
    Lower (PosetRO (Pair F e)) lam := by
  refine ⟨real F e,fun i j hij b hag => ?_⟩
  by_contra hne
  obtain ⟨p,hp⟩ := exists_below hne
  obtain ⟨q,hq,k,hi,hj⟩ := p.splitBits _ _ hij
  have hl : condition q ≤ b ⊓ real F e i k := le_inf ((condition_mono hq).trans hp) (bit hi)
  rw [hag k] at hl
  exact positive q (bot_unique ((le_inf (hl.trans inf_le_right)
    (show condition q ≤ (real F e j k)ᶜ from bit hj)).trans inf_compl_eq_bot.le))

theorem meets_hit {p : Pair F e} {t : (Fin 2) → Labels} {c : Cylinder (Fin 2)}
    (h : Meets p.data.bits t c) : condition p ≤ hit c (fun i => real F e (t i)) :=
  le_iInf fun a => bit (h _ _ _ a.property)

theorem avoid_hit {p : Pair F e} {t : (Fin 2) → Labels} {c : Cylinder (Fin 2)}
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
theorem excluded {p : Pair F e} {n m : ℕ} {t : (Fin 2) → Labels}
    (ht : (n,m,t) ∈ p.data.neg) :
    condition p ≤ (openValue (weight F e n m) (fun i => real F e (t i)))ᶜ := by
  refine le_compl_iff_disjoint_right.mpr (disjoint_iSup_iff.mpr fun c =>
    disjoint_iff_inf_le.mpr (dense_le fun q hq => ?_))
  obtain ⟨r,hr,hrp⟩ := refine_principal (hq.trans inf_le_left)
  have hu := (condition_mono hr).trans (hq.trans inf_le_right)
  obtain ⟨s,hs,v,hv,hsv⟩ := event_refine (hu.trans inf_le_left)
  exact (avoid_hit (s.apart n m t c ((more (hs.trans hrp)).2.2 ht) ((more hsv).2.1 hv))
    ((condition_mono hs).trans (hu.trans inf_le_right))).elim

/-- The trace of the second forcing reads the mixed first-stage table. -/
theorem trace (F : Table P) (e : Roster) (n : ℕ) (t : Square) :
    test F e n (fun i => real F e (t i)) = mix (F t) (value F e n) := by
  apply le_antisymm
  · refine iSup_le fun m => dense_le fun p hp => ?_
    by_cases h : (n,m,t) ∈ p.data.neg
    · obtain ⟨a,ha,hw⟩ := p.past n m t h
      exact ⟨p,le_rfl,le_iSup_of_le a (le_inf ((pull_iff p _).mpr ha) (val_intro hw))⟩
    obtain ⟨q,hq,c,hc,hm⟩ := p.cover n m t h
    have hopen : condition q ≤ openValue (weight F e n m) (fun i => real F e (t i)) :=
      le_iSup_of_le c (le_inf (event_intro hc) (meets_hit hm))
    exact (positive q (bot_unique
      ((le_inf hopen ((condition_mono hq).trans hp)).trans inf_compl_eq_bot.le))).elim
  · refine iSup_le fun a => dense_le fun p hp => ?_
    obtain ⟨q,hq,r,hr,hqr⟩ := event_refine (hp.trans inf_le_right)
    have hq' := (pull_iff q _).mp ((condition_mono hq).trans (hp.trans inf_le_left))
    obtain ⟨s,hs,m,hm⟩ := q.exclude n t hq' (hr.mono (more hqr))
    exact ⟨s,hs.trans hq,le_iSup_of_le m (excluded hm)⟩

theorem represented (he : Function.Surjective e) (p : Pair F e) :
    ∃ n a, pull F e (condition p.base) ⊓ value F e n a = condition p := by
  obtain ⟨n,hn⟩ := p.data.bounded
  obtain ⟨a,ha⟩ := he (some p.data)
  refine ⟨n,a,le_antisymm (dense_le fun q hq => ?_)
    (le_inf ((pull_iff _ _).mpr le_rfl) (val_intro ⟨p.data,ha,hn,le_rfl⟩))⟩
  obtain ⟨r,hr,t,⟨d,heq,_,hd⟩,hrt⟩ := event_refine (hq.trans inf_le_right)
  obtain rfl := Option.some.inj (ha.symm.trans heq)
  obtain ⟨u,hu,hup⟩ := refine_principal
    ((pull_iff r _).mp ((condition_mono hr).trans (hq.trans inf_le_left)))
  exact ⟨r.move hu,le_trans (show r.move hu ≤ r from ⟨hu,le_rfl⟩) hr,
    condition_mono (show r.move hu ≤ p from ⟨hup,(more hrt).trans hd⟩)⟩
end IU.Model1636.Steps.Pair
