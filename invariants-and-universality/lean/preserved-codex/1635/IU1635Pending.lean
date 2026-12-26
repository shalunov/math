import IU1635Locked
/-! Sh:175a 1.16A. Reserve the deciding witnesses for the new
sources as well as the old ones, without adding the new images. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section
universe u
namespace IU1635.Gates.Script
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual
open DeltaCount (Stage)
open MixedSupport.Gate
variable {Λ θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
variable (s : Script g) {A : Set (Stage θ)}

local notation "E" => Set (T × Atom)

def Saturate (A : Set T) :=
  ∀ (p : g.OrderAt A) (K : E), #K < ν → (∀ u ∈ K, u.1 ∈ A) →
    ∃ q ≤ p, ∀ {t x y z w}, (t,.image x z) ∈ q.val.2.entries ∪ K →
      (t,.image y w) ∈ q.val.2.entries ∪ K → Ready s.real t x y q.val.1 q.val.2

theorem pending_round (h : Hyp (succ ν) θ ν) (cap : Captures s.real) (hA : IsLowerSet A)
    (hc : ∀ t ∈ A, EarlyCC g t) {K : E} (hk : #K < ν) (hs : ∀ u ∈ K, u.1 ∈ A)
    {p : g.OrderAt A} (r : Fiber p) :
    ∃ q ≤ r, ∀ {t x y z w}, (t,.image x z) ∈ r.val.val.2.entries ∪ K →
      (t,.image y w) ∈ r.val.val.2.entries ∪ K → Ready s.real t x y q.val.val.1 q.val.val.2 := by
  let U := r.val.val.2.entries ∪ K
  have hu : #U < ν := (mk_union_le _ _).trans_lt (add_lt_of_lt h.reg.aleph0_le r.val.val.2.small hk)
  let I := U × U
  have hi : #I < ν := by
    rw [show I = (U × U) from rfl,mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt h.reg.aleph0_le hu hu
  let X (i : I) := atomSourceOrTarget i.1.val.2
  let Y (i : I) := atomSourceOrTarget i.2.val.2
  let D (i : I) (q : Fiber p) :=
    Ready s.real i.1.val.1 (X i) (Y i) q.val.val.1 q.val.val.2
  have hd (i : I) (q : Fiber p) : ∃ b ≤ q, D i b := by
    have ht := i.1.property.elim (r.val.property.1 _) (hs _)
    obtain ⟨v,hv,hW,he⟩ := s.prior_pair h cap hA _ ht (hc _ ht) (X i) (Y i) q.val
    refine ⟨⟨v,?_⟩,hv,hW⟩
    intro j hj
    exact (Set.ext (he j (hj ht))).trans (q.property j hj)
  obtain ⟨q,hq,hD⟩ := meet_small_dense (fiber_closed h.reg p) hi D hd
    (fun _ _ _ h hh => ready_mono s.real hh h.1 h.2) r
  exact ⟨q,hq,fun {_ _ _ _ _} e f => hD (⟨_,e⟩,⟨_,f⟩)⟩

theorem saturate_segment (h : Hyp (succ ν) θ ν) (cap : Captures s.real)
    (hA : IsLowerSet A) (hc : ∀ t ∈ A, EarlyCC g t)
    (ih : ∀ t ∈ A, s.Saturate (Iio t)) : s.Saturate A := by
  classical
  intro p K hk hs
  let u : Fiber p := ⟨p,fun _ _ => rfl⟩
  by_cases ho : ℵ₀ < ν
  · choose f hf using s.pending_round h cap hA hc hk hs (p := p)
    let I := ULift.{u} ℕ
    let r (i : I) := (f^[i.down]) u
    have hr : Antitone r := by
      have ha : Antitone (fun n : ℕ => f^[n] u) := by
        apply antitone_nat_of_succ_le
        intro n
        rw [Function.iterate_succ_apply']
        exact (hf _).1
      exact fun _ _ h => ha h
    have hi : #I < ν := by
      change #(ULift.{u} ℕ) < ν
      rw [mk_uLift,mk_nat,Cardinal.lift_aleph0]
      exact ho
    obtain ⟨q,hq,he⟩ := fiber_chain h.reg hi r hr
    refine ⟨q.val,hq (ULift.up 0),?_⟩
    have take (a : T × Atom) (ha : a ∈ q.val.val.2.entries ∪ K) :
        ∃ i : I, ∀ j ≥ i, a ∈ (r j).val.val.2.entries ∪ K := by
      rcases ha with ha|ha
      · rw [he] at ha
        obtain ⟨i,hᵢ⟩ := mem_iUnion.mp ha
        exact ⟨i,fun _ hj => Or.inl ((hr hj).2.2 hᵢ)⟩
      exact ⟨ULift.up 0,fun _ _ => Or.inr ha⟩
    intro t x y z w e m
    obtain ⟨i,hᵢ⟩ := take _ e
    obtain ⟨j,hj⟩ := take _ m
    let k := max i j
    have hw := (hf (r k)).2 (hᵢ k (le_max_left i j)) (hj k (le_max_right i j))
    have hn : q ≤ f (r k) := by
      change q ≤ f ((f^[k.down]) u)
      rw [← Function.iterate_succ_apply' f k.down u]
      exact hq (ULift.up (k.down + 1))
    exact ready_mono s.real hw hn.1 hn.2
  let U := p.val.2.entries ∪ K
  have hu : #U < ν := (mk_union_le _ _).trans_lt (add_lt_of_lt h.reg.aleph0_le p.val.2.small hk)
  have hfin := lt_aleph0_iff_set_finite.mp (hu.trans_le (le_of_not_gt ho))
  rcases finite_last _ (hfin.image Prod.fst) with h0|⟨m,hm,hmax⟩
  · refine ⟨p,le_rfl,?_⟩
    intro t x y z w hx
    have he : t ∈ Prod.fst '' U := ⟨_,hx,rfl⟩
    rw [h0] at he
    exact he.elim
  have hmA : m ∈ A := by
    obtain ⟨a,ha,rfl⟩ := hm
    exact ha.elim (p.property.1 _) (hs _)
  let v : g.OrderAt (Iic m) := ⟨p.val,fun _ he => hmax _ (mem_image_of_mem _ (Or.inl he)),p.property.2⟩
  have hK : ∀ a ∈ K, a.1 ∈ Iic m := fun a ha => hmax _ ⟨a,Or.inr ha,rfl⟩
  obtain ⟨q,hq,hd⟩ := s.pending_round h cap (isLowerSet_Iic m) (fun t ht => hc t (hA ht hmA))
    hk hK (p := v) ⟨v,fun _ _ => rfl⟩
  let W := {a ∈ K | a.1 < m}
  obtain ⟨w,hw,hw'⟩ := ih m hmA (MixedSupport.Gate.read g (isLowerSet_Iio m) q.val)
    W ((mk_le_mk_of_subset (sep_subset _ _)).trans_lt hk) (fun _ e => e.2)
  obtain ⟨r,hr,he,hfixed⟩ := lift_unchanged g h.reg (isLowerSet_Iio m)
    Iio_subset_Iic_self q.val w hw
  subst w
  refine ⟨⟨r.val,fun _ hz => hA (r.property.1 _ hz) hmA,r.property.2⟩,hr.trans hq,?_⟩
  intro i x y z b hx hy
  change (i,.image x z) ∈ r.val.2.entries ∪ K at hx
  change (i,.image y b) ∈ r.val.2.entries ∪ K at hy
  rcases (show i ≤ m from hx.elim (r.property.1 _) (hK _)).lt_or_eq with hi|hi
  · exact ready_mono s.real (hw' (t := i) (z := z) (w := b)
      (hx.imp (fun e => ⟨e,hi⟩) (fun e => ⟨e,hi⟩))
      (hy.imp (fun e => ⟨e,hi⟩) (fun e => ⟨e,hi⟩))) le_rfl ⟨le_rfl,fun _ h => h.1⟩
  · subst i
    have moved (a : Atom) : (m,a) ∈ r.val.2.entries ↔ (m,a) ∈ v.val.2.entries :=
      (hfixed m (lt_irrefl m) a).trans (Set.ext_iff.mp (q.property m (fun _ h => h)) a)
    exact ready_mono s.real (hd (hx.imp_left (moved _).mp) (hy.imp_left (moved _).mp)) hr.1 hr.2

theorem Saturate.complete {s : Script g} (hs : s.Saturate A) (h : ν.IsRegular) :
    s.CompleteAt A := by
  intro p
  obtain ⟨q,hq,hd⟩ := hs p ∅ (by simpa using (show (0 : Cardinal.{u}) < ν from aleph0_pos.trans_le h.aleph0_le))
    (fun _ e => e.elim)
  exact ⟨q,hq,fun {_ _ _ _ _} e f => hd (Or.inl e) (Or.inl f)⟩

end IU1635.Gates.Script
