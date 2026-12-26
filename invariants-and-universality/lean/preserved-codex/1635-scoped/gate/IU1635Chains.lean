import IU1635
import MixedGatePrefixMask
import MixedStageDTwo
/-! Retain the original prefix masks on the very stations used by
the recursive signed order. Use only the support and D² API. -/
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

def real : Realization g :=
  ⟨s.H,s.M,s.R,s.trans,s.station,s.sym,s.refl,s.tests⟩

theorem capture_iff (m : Stations θ ν) (f : T → Bank θ ν) :
    Captures (m.script f).real ↔ m.carries f prefixMask :=
  captures_iff_prefix _

theorem captured (h : Hyp (succ ν) θ ν) (f : T → Bank θ ν) :
    ∃ m : Stations θ ν, Captures (m.script f).real := by
  obtain ⟨m,hm⟩ := Stations.select f prefixMask h
  exact ⟨m,(capture_iff m f).mpr hm⟩

theorem dTwo_of_ready (p : g.Full)
    (hs : SourceComplete s.real p.val.1 p.val.2)
    (ht : ∀ u ∈ p.val.2.entries, u.2.targetVertex ∈ p.val.2.graph.vertices) :
    s.DTwo p := by
  refine ⟨fun d a ha => strict (F := s.real) (p := p) hs ht ha d,?_⟩
  intro i x y z w hx hy e d a ha he hx' hy' r hr
  obtain ⟨v,hv,hv',hd,hc⟩ := hs hx hy
  have hrv : r ≤ v := by
    change r.val ≤ v.val
    rw [hr]
    exact ⟨ha.trans hv,(vertical_before i s.real a p.val.2 d).trans (hc e d a ha he hx' hy')⟩
  exact hd.imp ((condition_mono hrv).trans) ((condition_mono hrv).trans)

theorem marked_one (h : ν.IsRegular) (a : g.Full) (hda : s.DTwo a) :
    ∃ b ≤ a, s.Prepared b := by
  classical
  obtain ⟨q,hq,S,hs,ht,ho,hc⟩ := s.pads h a
  let I := Prod.fst '' a.val.2.entries
  let f := firstGraphEnsureVertices h S hs a.val.2.graph
  let J := {t ∈ I ×ˢ f.vertices | ∀ x, (t.1,.image x t.2) ∉ a.val.2.entries}
  let ban (t : T × V) := (t.1,ExactAtom.outside t.2)
  have hi : #I < ν := mk_image_le.trans_lt a.val.2.small
  have hj : #J < ν := by
    apply (mk_le_mk_of_subset (sep_subset _ _)).trans_lt
    rw [mk_setProd]
    exact mul_lt_of_lt h.aleph0_le hi f.small
  let d : Data θ ν := ⟨f,a.val.2.entries ∪ ban '' J,
    (mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le a.val.2.small (mk_image_le.trans_lt hj))⟩
  have pad : Pads a.val.2 d := by
    refine ⟨⟨firstGraphEnsureVertices_le h S hs a.val.2.graph,subset_union_left⟩,?_⟩
    intro i y hy
    rcases hy with hh|⟨⟨j,z⟩,hz,he⟩
    · exact Or.inl hh
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (j,.outside z) = (i,y) from he)
      exact Or.inr ⟨z,rfl,hz.2⟩
  have supp : Prod.fst '' d.entries ⊆ I := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht with ht|⟨u,hu,rfl⟩
    · exact mem_image_of_mem _ ht
    · exact hu.1.1
  let b := insert q d (s.legal_pads pad (lower_prep a.property.2 hq))
  refine ⟨b,⟨hq,pad.1⟩,s.dTwo_pads hda pad hq,?_,?_,?_,?_⟩
  · rintro u (hu|⟨t,ht',rfl⟩)
    · exact Or.inr (ht u hu)
    · exact ht'.1.2
  · intro i hi z hz
    by_cases he : ∃ x, (i,.image x z) ∈ a.val.2.entries
    · exact Or.inl ⟨he.choose,Or.inl he.choose_spec⟩
    · exact Or.inr (Or.inr ⟨(i,z),⟨⟨supp hi,hz⟩,fun x hx => he ⟨x,hx⟩⟩,rfl⟩)
  · exact fun i hi j hj hn z hz => ho i (supp hi) j (supp hj) hn z (fun he => hz (Or.inr he))
  · exact fun i x z hz y hy hn => hc i x z (pad.image hz) y hy (fun he => hn (Or.inr he))

def EarlyCC (g : Gates θ ν) (i : T) :=
  ActivatedNamedComparable V (Data θ ν) (fun d => g.live (cut i d))

def CompleteAt (A : Set T) :=
  ∀ p : g.OrderAt A, ∃ q ≤ p, SourceComplete s.real q.val.1 q.val.2

theorem early_cc (h : Hyp (succ ν) θ ν) (ha : s.Amalgamation) (k : T)
    (hd : s.CompleteAt (Iio k)) : EarlyCC g k := by
  classical
  obtain ⟨_,e,he⟩ := size h s.signed
  let t : T := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr (aleph0_pos.trans_le h.big)⟩
  have hev : g.live (cut k (e t)) = ⊤ := top_unique ((he t).ge.trans (live_le_cut g k _))
  apply activated_comparable_of_global_cover _ (e t) hev
  intro A p ht
  let J := {w : Data θ ν × g.Full // s.Prepared w.2 ∧ w.2.val.2 ≤ cut k w.1}
  let a (j : J) := j.val.2
  let F (i : V) (j : J) := A i j.val.1 ⊓ condition (a j).val.1
  have hf (i : V) : (⨆ j, F i j) = ⊤ := by
    apply eq_top_of_all_roSet
    intro r
    apply (roSet_iSup _ _).mpr
    intro u _
    obtain ⟨v,hv,d,hv'⟩ := condition_choose (show condition u ≤ ⨆ d, A i d ⊓ g.live (cut k d) by
      rw [ht i]; exact le_top)
    obtain ⟨w,hw,hl⟩ := refine_live (hv'.trans inf_le_right)
    obtain ⟨w',hw',hs⟩ := hd ⟨(w,cut k d),fun _ hz => hz.2,hl⟩
    obtain ⟨y,hy,_,hy',ht'⟩ := targets_dense h.reg w'
    have hyp : SourceComplete s.real y.val.1 y.val.2 := by
      intro t x z a b ha hb
      rw [hy'] at ha hb
      exact ready_mono s.real (hs ha hb) hy.1 hy.2
    obtain ⟨x,hx,hx'⟩ := s.marked_one h.reg (Gates.insert _ _ y.property.2)
      (s.dTwo_of_ready _ hyp ht')
    have hle := hx.1.trans (hy.1.trans (hw'.1.trans hw))
    exact ⟨x.val.1,hle.trans hv,⟨(d,x),hx',hx.2.trans (hy.2.trans hw'.2)⟩,
      (condition_le_iff _ _).mp (le_inf ((condition_mono hle).trans (hv'.trans inf_le_left)) le_rfl)⟩
  choose D htot hle hu using fun i => arbitrary_cover_partition (F i) (hf i)
  have hl (i : V) (j : J) (t : T) (x z : V) (hz : (x,z) ∈ (s.fields h.reg a).moves j t) :
      D i j ≤ printedAllowedValue (s.M t) x (check (L z)) :=
    (hle i j).trans (inf_le_right.trans (s.allowed (p := a j) hz).2)
  obtain ⟨q,hq,i,j,hij,b,c,hc,hread⟩ := namedPair s.M (s.fields h.reg a) h D htot hu hl p
  have hb := hread.trans (inf_le_left.trans (hle i b))
  have hc' := hread.trans (inf_le_right.trans (hle j c))
  obtain ⟨r,hr,hrb,hrc⟩ := common (le_inf (hb.trans inf_le_right) (hc'.trans inf_le_right))
  obtain ⟨u,hur,w,hwb,hwc,hw⟩ := ha (a b) (a c) b.property.1 c.property.1
    (s.clean h.reg a hc) r hrb hrc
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

end Script
end Gates
end IU1635
