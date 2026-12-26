import IU1635Union
/-! Localize the named comparison to one proper prefix to avoid any
assumption of the chain condition of the order under construction. -/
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

def upFull {A : Set T} (x : g.OrderAt A) : g.Full := insert _ _ x.property.2

theorem prepared_before {a : g.Full} (ha : s.Prepared a) (k : T) :
    s.Prepared (upFull (prior k a)) := by
  have trunc (p : P) (d : V) :
      s.truncation p (upFull (prior k a)).val.2 d = cut k (s.truncation p a.val.2 d) :=
    data_ext rfl fun _ _ => ⟨fun e => ⟨⟨e.1.1,e.2⟩,e.1.2⟩,fun e => ⟨⟨e.1.1,e.2⟩,e.1.2⟩⟩
  have supp {i : T} (hi : i ∈ Prod.fst '' (upFull (prior k a)).val.2.entries) :
      i ∈ Prod.fst '' a.val.2.entries ∧ i < k := by
    obtain ⟨u,hu,rfl⟩ := hi
    exact ⟨mem_image_of_mem _ hu.1,hu.2⟩
  refine ⟨⟨?_,?_⟩,fun u hu => ha.2.1 u hu.1,?_,?_,?_⟩
  · intro d p hp
    rw [trunc]
    exact (prior k (insert _ _ (ha.1.1 d p hp))).property.2
  · intro i x y z w hx hy e d p hp he hx' hy' r hr
    apply ha.1.2 i x y z w hx.1 hy.1 e d p hp he hx' hy' r
    rw [hr,trunc]
    exact congrArg (fun f => (p,f)) (cut_keep (isLowerSet_Iio k) hx.2 _)
  · intro i hi z hz
    exact (ha.2.2.1 i (supp hi).1 z hz).imp
      (fun ⟨x,hx⟩ => ⟨x,hx,(supp hi).2⟩) (fun hn => ⟨hn,(supp hi).2⟩)
  · exact fun i hi j hj => ha.2.2.2.1 i (supp hi).1 j (supp hj).1
  · exact fun i x z hx => ha.2.2.2.2 i x z hx.1

/-- The cover uses marked conditions in Before k. Every call of
amalgamation therefore has support below k on both sides. -/
theorem compare_prefix (h : Hyp (succ ν) θ ν) (k : T) (sat : s.Saturate (Iio k)) :
    EarlyCC g k := by
  classical
  obtain ⟨_,e,he⟩ := size h s.signed
  let t : T := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr (aleph0_pos.trans_le h.big)⟩
  have hev : g.live (cut k (e t)) = ⊤ := top_unique ((he t).ge.trans (live_le_cut g k _))
  apply activated_comparable_of_global_cover _ (e t) hev
  intro C p ht
  let J := {w : Data θ ν × g.Before k // s.Prepared (upFull w.2) ∧ w.2.val.2 ≤ cut k w.1}
  let a (j : J) := upFull j.val.2
  let F (i : V) (j : J) := C i j.val.1 ⊓ condition (a j).val.1
  have hf (i : V) : (⨆ j, F i j) = ⊤ := by
    apply eq_top_of_all_roSet
    intro r
    apply (roSet_iSup _ _).mpr
    intro u _
    obtain ⟨v,hv,d,hv'⟩ := condition_choose (show condition u ≤ ⨆ d, C i d ⊓ g.live (cut k d) by
      rw [ht i]; exact le_top)
    obtain ⟨w,hw,hl⟩ := refine_live (hv'.trans inf_le_right)
    obtain ⟨w',hw',hs⟩ := sat.complete h.reg ⟨(w,cut k d),fun _ hz => hz.2,hl⟩
    obtain ⟨y,hy,_,hy',ht'⟩ := targets_dense h.reg w'
    have hyp : SourceComplete s.real y.val.1 y.val.2 := by
      intro t x z a b ha hb
      rw [hy'] at ha hb
      exact ready_mono s.real (hs ha hb) hy.1 hy.2
    obtain ⟨x,hx,hx'⟩ := s.marked_one h.reg (upFull y) (s.dTwo_of_ready _ hyp ht')
    have hle := hx.1.trans (hy.1.trans (hw'.1.trans hw))
    have hraw : x.val.2 ≤ cut k d := hx.2.trans (hy.2.trans hw'.2)
    have hlower : (prior k x).val.2 ≤ cut k d :=
      ⟨hraw.1,fun _ hu => ⟨hraw.2 hu,hu.2⟩⟩
    exact ⟨x.val.1,hle.trans hv,⟨(d,prior k x),s.prepared_before hx' k,hlower⟩,
      (condition_le_iff _ _).mp (le_inf ((condition_mono hle).trans (hv'.trans inf_le_left)) le_rfl)⟩
  choose D htot hle hu using fun i => arbitrary_cover_partition (F i) (hf i)
  have hl (i : V) (j : J) (t : T) (x z : V) (hz : (x,z) ∈ (s.fields h.reg a).moves j t) :
      D i j ≤ printedAllowedValue (s.M t) x (check (L z)) :=
    (hle i j).trans (inf_le_right.trans (s.allowed (p := a j) hz).2)
  obtain ⟨q,hq,i,j,hij,b,c,hc,hread⟩ := namedPair s.M (s.fields h.reg a) h D htot hu hl p
  have hb := hread.trans (inf_le_left.trans (hle i b))
  have hc' := hread.trans (inf_le_right.trans (hle j c))
  obtain ⟨r,hr,hrb,hrc⟩ := common (le_inf (hb.trans inf_le_right) (hc'.trans inf_le_right))
  obtain ⟨u,hur,w,hwb,hwc,hw⟩ := sat.amalgamate h.reg (a b) (a c) b.property.1 c.property.1
    (s.clean h.reg a hc) b.val.2.property.1 c.val.2.property.1 r hrb hrc
  let d : Data θ ν := ⟨w.graph,w.entries ∪ (b.val.1.entries ∪ c.val.1.entries),
    (mk_union_le _ _).trans_lt (add_lt_of_lt h.reg.aleph0_le w.small
      ((mk_union_le _ _).trans_lt (add_lt_of_lt h.reg.aleph0_le b.val.1.small c.val.1.small)))⟩
  have hl : (cut k d).entries ⊆ w.entries := by
    rintro z ⟨hz,hzk⟩
    exact hz.elim id (fun e => e.elim (fun h => hwb.2 (b.property.2.2 ⟨h,hzk⟩))
      (fun h => hwc.2 (c.property.2.2 ⟨h,hzk⟩)))
  have he' := data_ext (x := cut k d) (y := cut k w) rfl
    (fun _ _ => ⟨fun he => ⟨hl he,he.2⟩,fun he => ⟨Or.inl he.1,he.2⟩⟩)
  have hd' : condition u ≤ g.live (cut k d) := by
    rw [he']
    exact (live_of_legal hw).trans (live_le_cut _ _ _)
  exact ⟨u,hur.trans (hr.trans hq),i,j,hij,b.val.1,c.val.1,d,
    ⟨hwb.1.trans b.property.2.1,fun _ he => Or.inr (Or.inl he)⟩,
    ⟨hwc.1.trans c.property.2.1,fun _ he => Or.inr (Or.inr he)⟩,
    le_inf ((condition_mono (hur.trans hr)).trans (le_inf (hb.trans inf_le_left)
      (hc'.trans inf_le_left))) hd'⟩

theorem all_segments (h : Hyp (succ ν) θ ν) (cap : Captures s.real) (ha : IsLowerSet A) :
    s.Saturate A := by
  have step {U : Set T} (hu : IsLowerSet U) (ih : ∀ t ∈ U, s.Saturate (Iio t)) :
      s.Saturate U :=
    s.saturate_segment h cap hu (fun t ht => s.compare_prefix h t (ih t ht)) ih
  apply step ha
  intro t ht
  clear ht
  induction t using (wellFounded_lt (α := T)).induction with
  | h t ih => exact step (isLowerSet_Iio t) ih

theorem clean_pair (h : Hyp (succ ν) θ ν) (cap : Captures s.real) : s.Amalgamation := by
  intro a b ha hb hc
  exact (s.all_segments h cap (A := univ) (fun _ _ _ _ => trivial)).amalgamate h.reg a b ha hb hc
    a.property.1 b.property.1

end IU1635.Gates.Script
