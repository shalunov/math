import MixedSupportGateMask

/-! From literal membership of ordinal masks in the chosen station hulls
to simultaneous strict-cut witnesses on actual earlier orders. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "Q" => Prep θ ν
local notation "B" => PosetRO Q
local notation "Atom" => ExactAtom V
local notation "R" => Data θ ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
variable (F : Realization g)

theorem prefix_decide (t : T) (x y : V) (p : g.Before t) :
    ∃ q ≤ p, condition q ≤ F.bit t x y ∨ condition q ≤ (F.bit t x y)ᶜ := by
  let D (i : Bool) := if i then F.bit t x y else (F.bit t x y)ᶜ
  have h : condition p ≤ ⨆ i, D i := by
    refine le_top.trans ?_
    rw [← (sup_compl_eq_top : F.bit t x y ⊔ (F.bit t x y)ᶜ = ⊤)]
    exact sup_le (le_iSup D true) (le_iSup D false)
  obtain ⟨q,hq,i,hi⟩ := condition_choose h
  exact ⟨q,hq,by cases i; exact Or.inr hi; exact Or.inl hi⟩

theorem meets (t : T) (x y : V) (p : g.Before t) :
    ∃ q ≤ p, ∃ w : g.Before t, q ≤ w ∧
      (condition w ≤ F.bit t x y ∨ condition w ≤ (F.bit t x y)ᶜ) ∧
      ∃ d : R, w.val.2 = cut t d ∧
        condition q.val.1 ≤ Bank.wideGreedy g.live (g.mixed_gate (Eligible F t (x,y))) d := by
  let E := g.mixed_gate (Eligible F t (x,y))
  obtain ⟨r,hr,hd⟩ := prefix_decide F t x y p
  let r' : g.Full := ⟨r.val,fun _ _ => trivial,r.property.2⟩
  have heq : read g (isLowerSet_Iio t) r' = r := by
    refine Subtype.ext (Prod.ext rfl (data_ext rfl ?_))
    intro i a
    exact ⟨fun h => h.1,fun h => ⟨h,r.property.1 _ h⟩⟩
  have he : condition r'.val.1 ≤ E r'.val.2 := by
    refine g.mixed_gate_intro _ r' ⟨r.property.1,?_⟩
    dsimp only
    rw [heq]
    exact hd
  obtain ⟨a,ha,d,hd'⟩ := condition_choose (he.trans
    (Bank.wideGreedy_covers_eligible g.live E (g.mixed_gate_live _) r'.val.2))
  obtain ⟨b,hb,k,hk⟩ := condition_choose (show condition a ≤
    ⨆ k : {v : Data θ ν // v ≤ r'.val.2 ∧ v ≤ d}, g.live k.val from hd'.trans inf_le_right)
  obtain ⟨c,hc,hcok⟩ := g.mixed_live_elim hk
  have hcA := (condition_mono (hc.trans hb)).trans (hd'.trans inf_le_left)
  obtain ⟨f,hf,v,hfv,hv,hD⟩ := g.mixed_gate_elim (D := Eligible F t (x,y))
    (hcA.trans (Bank.wideGreedy_eligible g.live E d))
  let s : g.Full := ⟨(f,k.val),fun _ _ => trivial,g.mixed_down hf hcok⟩
  have hsr : s ≤ r' := ⟨hf.trans (hc.trans (hb.trans ha)),k.property.1⟩
  have hsv : s ≤ v := ⟨hfv,by change k.val ≤ v.val.2; rw [hv]; exact k.property.2⟩
  refine ⟨read g (isLowerSet_Iio t) s, (read_mono g (isLowerSet_Iio t) hsr).trans
    (heq.le.trans hr),read g (isLowerSet_Iio t) v,read_mono g (isLowerSet_Iio t) hsv,
    hD.2,d,?_,(condition_mono hf).trans hcA⟩
  exact congrArg (cut t) hv

theorem vertical_mono (F : Realization g) {a b : Q} {r s : R}
    (hab : a ≤ b) (hrs : r ≤ s) {d e : V} (hed : e ≤ d) :
    vertical F a r d ≤ vertical F b s e :=
  ⟨(firstGraphRestrict_mono d hrs.1).trans (firstGraphRestrict_nested _ hed),
    fun _ hu => ⟨hrs.2 hu.1,(condition_mono hab).trans
      (hu.2.trans (strictNamedStationCut_mono _ _ hed))⟩⟩

theorem ready_mono {t : T} {x y : V} {a b : Q} {r s : R}
    (hw : Ready F t x y a r) (ha : b ≤ a) (hr : s ≤ r) : Ready F t x y b s := by
  obtain ⟨w,hw,hw',hd,hc⟩ := hw
  exact ⟨w,ha.trans hw,(cut_mono t hr).trans hw',hd,fun e d b' hb hi hx hy =>
    (vertical_mono F le_rfl (cut_mono t hr) le_rfl).trans (hc e d b' (hb.trans ha) hi hx hy)⟩

theorem one_pair (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (hCC : g.CC) (cap : Captures F) {A : Set T} (hA : IsLowerSet A)
    (t : T) (ht : t ∈ A) (x y : V) (p : g.OrderAt A) :
    ∃ q ≤ p, Ready F t x y q.val.1 q.val.2 ∧
      ∀ j, t ≤ j → ∀ a, (j,a) ∈ q.val.2.entries ↔ (j,a) ∈ p.val.2.entries := by
  obtain ⟨s,hs,w,hsw,hD,r,hr,hM⟩ := meets F t x y (read g (isLowerSet_Iio t) p)
  obtain ⟨q,hq,eq,late⟩ := lift_unchanged g hν (isLowerSet_Iio t)
    (fun _ hj => hA (le_of_lt (mem_Iio.1 hj)) ht) p s hs
  subst s
  refine ⟨q,hq,⟨w,hsw.1,hsw.2,hD,?_⟩,fun j hj => late j (not_lt_of_ge hj)⟩
  intro e d b hb he hx hy
  apply vertical_below_of_mark F hsw.2
  rw [hr]
  have h := Bank.bounds hν hGCH x hCC (fun z => Mark F.height (cut t z))
    (fun z => mark_total hν F.height (height_cofinal F hν) (cut t z))
    (fun u => g.mixed_gate (Eligible F t u)) (fun _ => g.mixed_gate_live _)
    (J := F.chain t) (F.transitive t) (cap t).1 (cap t).2 e d x y b he hx hy r
  exact (le_inf le_rfl ((condition_mono hb).trans hM)).trans
    (h.trans (iSup_le fun v => mark_mono F.height (cut t r) v.property.le))

end MixedSupport.Gate
