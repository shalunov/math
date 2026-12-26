import IU892DPasteLocus

/-! Internal Baire pasting over the cylinder basis. All indices, words,
codes and subsets in this file belong to the same membership model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
open Paste
universe u
variable {M : Type u} [L.Structure M]
variable {w c W J A s b y i j k n x : M}

/-- The open approximation is the union of cylinders on which the
complement of A is meager. The two possible errors are covered using
internal real choice. The uncovered boundary is nowhere dense by the
local dichotomy. Repeated words and repeated pairs are permitted. -/
theorem baire_of_word_dichotomy (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (ha : Sub A c)
    (hW : Graph W w) (hWr : ∀ s, (∃ i, Get W i s) ↔ Word s w)
    (hJ : Graph J w) (hJr : ∀ p, (∃ k, Get J k p) ↔ ∃ i j, i ∈ₘ w ∧ j ∈ₘ w ∧ OP p i j)
    (hloc : ∀ s, Word s w →
      (∃ b, MeagerIn b c w ∧ ∀ x, x ∈ₘ A → Sub s x → x ∈ₘ b) ∨
      ∃ t, Word t w ∧ Sub s t ∧ ∃ b, MeagerIn b c w ∧
        ∀ x, x ∈ₘ c → Sub t x → ¬ x ∈ₘ A → x ∈ₘ b) :
    BaireIn A c w := by
  have words : ListsWords W w := ⟨hW,hWr⟩
  have pairs : ListsPairs J w := ⟨hJ,hJr⟩
  obtain ⟨B,hB⟩ := Z.diff c A
  obtain ⟨o,ho,hopen⟩ := locus_open Z B c w
  obtain ⟨v,hv,_⟩ := locus_open Z A c w
  obtain ⟨m,hm,hmo⟩ := locus_exception Z hw ad hc words pairs ho
  obtain ⟨q,hq,hqv⟩ := locus_exception Z hw ad hc words pairs hv
  obtain ⟨d,hd⟩ := Z.join o v
  obtain ⟨r,hr⟩ := Z.diff c d
  have nowhere : Nowhere r c w := by
    refine ⟨fun x hx => ((hr x).mp hx).1, fun s hs => ?_⟩
    rcases hloc s hs with h | ⟨t,ht,hst,b,hb,hcov⟩
    · refine ⟨s,hs,fun _ h' => h',fun x hx hsx => ?_⟩
      obtain ⟨hxc,hxd⟩ := (hr x).mp hx
      exact hxd ((hd x).mpr (.inr ((hv x).mpr ⟨hxc,s,hs,hsx,h⟩)))
    · have thin : LocalThin B t c w := by
        refine ⟨b,hb,fun x hx htx => ?_⟩
        obtain ⟨hxc,hxa⟩ := (hB x).mp hx
        exact hcov x hxc htx hxa
      refine ⟨t,ht,hst,fun x hx htx => ?_⟩
      obtain ⟨hxc,hxd⟩ := (hr x).mp hx
      exact hxd ((hd x).mpr (.inl ((ho x).mpr ⟨hxc,t,ht,htx,thin⟩)))
  obtain ⟨m',hm'⟩ := Z.join m q
  obtain ⟨e,he⟩ := Z.join m' r
  refine ⟨ha,o,e,hopen,MeagerIn.add_nowhere Z hw (join_meager Z hm hq hm') nowhere he,
    fun x hx => ?_⟩
  constructor
  · intro hxa
    have hxd : x ∈ₘ d := by
      by_contra hn
      exact hx ((he x).mpr (.inr ((hr x).mpr ⟨ha x hxa,hn⟩)))
    rcases (hd x).mp hxd with hxo | hxv
    · exact hxo
    · exact (hx ((he x).mpr (.inl ((hm' x).mpr (.inr (hqv x hxv hxa)))))).elim
  · intro hxo
    by_contra hxa
    have hxb := (hB x).mpr ⟨hopen.1 x hxo,hxa⟩
    exact hx ((he x).mpr (.inl ((hm' x).mpr (.inl (hmo x hxo hxb)))))

#check baire_of_word_dichotomy
#print axioms baire_of_word_dichotomy
end IU.SmallTests
