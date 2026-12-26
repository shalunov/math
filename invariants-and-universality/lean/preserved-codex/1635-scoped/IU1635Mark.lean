import IU1635Pads
/-! All marking clauses follow from the D² density step. New bans
survive every target truncation and do not change the list of images. -/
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

def Pads (d e : Data θ ν) :=
  e ≤ d ∧ ∀ i a, (i,a) ∈ e.entries → (i,a) ∈ d.entries ∨
    ∃ z, a = .outside z ∧ ∀ x, (i,.image x z) ∉ d.entries

theorem Pads.image {d e : Data θ ν} (h : Pads d e) {i x z}
    (he : (i,.image x z) ∈ e.entries) : (i,.image x z) ∈ d.entries := by
  rcases h.2 _ _ he with h|⟨_,h,_⟩
  · exact h
  · cases h

theorem Pads.restrict {d e : Data θ ν} (h : Pads d e) (p : P) (z : V) :
    Pads (s.truncation p d z) (s.truncation p e z) := by
  refine ⟨⟨firstGraphRestrict_mono z h.1.1,fun _ he => ⟨h.1.2 he.1,he.2⟩⟩,?_⟩
  intro i a he
  rcases h.2 i a he.1 with ha|⟨y,rfl,hy⟩
  · exact Or.inl ⟨ha,he.2⟩
  · exact Or.inr ⟨y,rfl,fun x hm => hy x hm.1⟩

include s in
theorem legal_pads {d e : Data θ ν} (h : Pads d e) {p : P} (hl : g.Legal p d) :
    g.Legal p e := by
  intro i a ha
  let r := prior i (insert p d hl)
  have hle : (p,cut i e) ≤ r.val := ⟨le_rfl,cut_mono i h.1⟩
  have ok (z : V) (hn : ∀ x, (i,.image x z) ∉ d.entries)
      (b : Atom) (hb : (i,b) ∈ e.entries) :
      r.val ∈ g.two i (.outside z) b ∧ r.val ∈ g.two i b (.outside z) := by
    rw [(s.tests i r).2,(s.tests i r).2]
    cases b with
    | outside w =>
      rw [stageTwoTest,stageTwoTest]
      exact ⟨le_top,le_top⟩
    | image x w =>
      have ne : w ≠ z := fun eq => hn x (eq ▸ h.image hb)
      rw [stageTwoTest,stageTwoTest,ite_eq_right ne.symm,ite_eq_right ne]
      exact ⟨le_top,le_top⟩
  rcases h.2 i a ha with h'|⟨z,rfl,hn⟩
  · refine ⟨(g.one _ _).lower hle (hl _ _ h').1,?_⟩
    intro b hb
    apply (g.two _ _ _).lower hle
    rcases h.2 i b hb with h''|⟨z,rfl,hn⟩
    · exact (hl _ _ h').2 _ h''
    · exact (ok z hn a ha).2
  · exact ⟨(g.one _ _).lower hle (((s.tests i r).1 _).mpr (by rw [stageOneTest]; exact le_top)),
      fun b hb => (g.two _ _ _).lower hle (ok z hn b hb).1⟩

theorem dTwo_pads {a b : g.Full} (hd : s.DTwo a) (h : Pads a.val.2 b.val.2)
    (hp : b.val.1 ≤ a.val.1) : s.DTwo b := by
  refine ⟨fun d p hq => s.legal_pads (h.restrict s p d) (hd.1 d p (hq.trans hp)),?_⟩
  intro i x y z w hx hy k d p hq he hx' hy' r hr
  let u := insert _ _ (hd.1 d p (hq.trans hp))
  have hle : r ≤ prior i u := by
    change r.val ≤ _
    rw [hr]
    exact ⟨le_rfl,cut_mono i (h.restrict s p d).1⟩
  exact (hd.2 i x y z w (h.image hx) (h.image hy) k d p (hq.trans hp) he hx' hy'
    (prior i u) rfl).imp ((condition_mono hle).trans) ((condition_mono hle).trans)

def DenseTwo := ∀ a : g.Full, ∃ b ≤ a, s.DTwo b

theorem marking (h : ν.IsRegular) (hd : s.DenseTwo) : s.Marking := by
  classical
  intro r
  obtain ⟨a,ha,hda⟩ := hd r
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
  refine ⟨b,(show b ≤ a from ⟨hq,pad.1⟩).trans ha,s.dTwo_pads hda pad hq,?_,?_,?_,?_⟩
  · rintro u (hu|⟨t,ht',rfl⟩)
    · exact Or.inr (ht u hu)
    · exact ht'.1.2
  · intro i hi z hz
    by_cases he : ∃ x, (i,.image x z) ∈ a.val.2.entries
    · exact Or.inl ⟨he.choose,Or.inl he.choose_spec⟩
    · exact Or.inr (Or.inr ⟨(i,z),⟨⟨supp hi,hz⟩,fun x hx => he ⟨x,hx⟩⟩,rfl⟩)
  · exact fun i hi j hj hn z hz => ho i (supp hi) j (supp hj) hn z (fun he => hz (Or.inr he))
  · exact fun i x z hz y hy hn => hc i x z (pad.image hz) y hy (fun he => hn (Or.inr he))

end Script
end Gates
end IU1635
