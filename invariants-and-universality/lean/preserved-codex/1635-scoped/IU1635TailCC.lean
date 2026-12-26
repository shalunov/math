import IU1635Finite
/-! From the literal local marking and clean-pair amalgamation steps
of 1.14 and 1.16 to the internal named chain condition. -/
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
local notation "X" => T ⊕ (V ⊕ V)

def src : Atom → V
  | .image x _ => x
  | .outside z => z

def addresses (d : Data θ ν) : Set X :=
  (fun u : T × Atom => Sum.inl u.1) '' d.entries ∪
  ((fun u : T × Atom => Sum.inr (Sum.inl (src u.2))) '' d.entries ∪
  ((fun u : T × Atom => Sum.inr (Sum.inr u.2.targetVertex)) '' d.entries ∪
  (fun z => Sum.inr (Sum.inr z)) '' d.graph.vertices))

def fields (h : ν.IsRegular) {J : Type u} (a : J → g.Full) : DTwoFields T J ν := by
  refine
    { host := fun j => (a j).val.2.graph
      moves := fun j t => {p | (t,.image p.1 p.2) ∈ (a j).val.2.entries}
      excluded := fun j t => {z | (t,.outside z) ∈ (a j).val.2.entries}
      ticket := fun j => addresses (a j).val.2
      small := ?_
      source := ?_
      target := ?_
      ban := ?_
      vertex := ?_
      functional := ?_
      injective := ?_
      ordered := ?_
      nonExcluded := ?_ }
  · intro j
    have hs := (a j).val.2.small
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le (mk_image_le.trans_lt hs)
      ((mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le (mk_image_le.trans_lt hs)
        ((mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le (mk_image_le.trans_lt hs)
          (mk_image_le.trans_lt (a j).val.2.graph.small))))))
  · intro j t x z hx
    exact ⟨Or.inl ⟨_,hx,rfl⟩,Or.inr (Or.inl ⟨_,hx,rfl⟩)⟩
  · intro j t x z hx
    exact Or.inr (Or.inr (Or.inl ⟨_,hx,rfl⟩))
  · intro j t z hz
    exact ⟨Or.inl ⟨_,hz,rfl⟩,Or.inr (Or.inr (Or.inl ⟨_,hz,rfl⟩))⟩
  · intro j z hz
    exact Or.inr (Or.inr (Or.inr ⟨z,hz,rfl⟩))
  · intro j t x y z hx hy
    exact (s.images (p := a j) hx hy).1.mp rfl
  · intro j t x y z hx hy
    exact (s.images (p := a j) hx hy).1.mpr rfl
  · intro j t x z hx
    exact (s.allowed (p := a j) hx).1
  · intro j t x z hx hz
    have he := ((s.tests t (prior t (a j))).2 (.image x z) (.outside z)).mp
      (((a j).property.2 t _ hx).2 _ hz)
    rw [stageTwoTest,ite_eq_left rfl] at he
    exact no_bottom _ he

theorem clean (h : ν.IsRegular) {J : Type u} (a : J → g.Full) {j k : J}
    (hc : RawCrossValid (s.fields h a) j k) : Clean (a j).val.2 (a k).val.2 := by
  obtain ⟨_,hv⟩ := rawDOne_pair_union_valid h (s.fields h a) j k hc
  refine ⟨hc.edgeAgree,fun i => ⟨?_,(hv i).2.2⟩⟩
  intro x y z w hx hy
  constructor
  · intro e
    subst y
    exact (hv i).1 x z w hx hy
  · intro e
    subst w
    exact (hv i).2.1 x y z hx hy

theorem common {p q r : P} (h : condition p ≤ condition q ⊓ condition r) :
    ∃ t ≤ p, t ≤ q ∧ t ≤ r := by
  obtain ⟨a,ha,ha'⟩ := (lower_mem_double _ _).mp
    ((condition_le_iff _ _).mp (h.trans inf_le_left)) p le_rfl
  obtain ⟨b,hb,hb'⟩ := (lower_mem_double _ _).mp
    ((condition_le_iff _ _).mp (h.trans inf_le_right)) a ha
  exact ⟨b,hb.trans ha,hb.trans ha',hb'⟩

set_option maxHeartbeats 1000000 in
theorem cc (h : Hyp (succ ν) θ ν) (hm : s.Marking) (ha : s.Amalgamation) : g.CC := by
  classical
  obtain ⟨_,e,he⟩ := size h s.signed
  let t : T := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr (aleph0_pos.trans_le h.big)⟩
  apply activated_comparable_of_global_cover _ (e t) (he t)
  intro A p ht
  let J := {w : Data θ ν × g.Full // s.Prepared w.2 ∧ w.2.val.2 ≤ w.1}
  let a (j : J) := j.val.2
  let F (i : V) (j : J) := A i j.val.1 ⊓ condition (a j).val.1
  have hf (i : V) : (⨆ j, F i j) = ⊤ := by
    apply eq_top_of_all_roSet
    intro r
    apply (roSet_iSup _ _).mpr
    intro u _
    obtain ⟨v,hv,d,hd⟩ := condition_choose (show condition u ≤ ⨆ d, A i d ⊓ g.live d by
      rw [ht i]; exact le_top)
    obtain ⟨w,hw,hl⟩ := refine_live (hd.trans inf_le_right)
    obtain ⟨x,hx,hx'⟩ := hm (insert _ _ hl)
    exact ⟨x.val.1,hx.1.trans (hw.trans hv),⟨(d,x),hx',hx.2⟩,
      (condition_le_iff _ _).mp (le_inf ((condition_mono (hx.1.trans hw)).trans
        (hd.trans inf_le_left)) le_rfl)⟩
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
  exact ⟨u,hur.trans (hr.trans hq),i,j,hij,b.val.1,c.val.1,w,hwb.trans b.property.2,hwc.trans c.property.2,
    le_inf ((condition_mono (hur.trans hr)).trans (le_inf (hb.trans inf_le_left)
      (hc'.trans inf_le_left))) (live_of_legal hw)⟩

end Script
end Gates
end IU1635
