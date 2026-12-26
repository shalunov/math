import IU892DMeasureBudget

/-! A common positive lower cut on a decreasing internal Borel sequence
precludes a null intersection. Apply continuity from below to the actual
sequence of complements and use the same denominator for the error. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
universe u
variable {M : Type u} [L.Structure M]
variable {mu c w f a o d : M}

theorem inter_nonnull (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (hf : Graph f w) (hb : ∀ i b, Get f i b → BorelSet b c w)
    (hdec : ∀ i j a b, i ∈ₘ j → Get f i a → Get f j b → Sub b a)
    (ha : MeetIn a c f w) (ho : One o) (hd : d ∈ₘ w)
    (hpos : ∀ i b, Get f i b → PositiveAt mu b o d) : ¬ NullBorel mu a c w := by
  intro hn
  obtain ⟨s,hs⟩ := Z.borels c w
  obtain ⟨g,hg,he⟩ := Z.makeMap w s (fun e =>
      ∃ b, Get (e (par f)) (e fstV) b ∧ DiffSet (e sndV) (e (par c)) b)
    (by apply D.ex; apply D.conj; apply D.Get; apply D.DiffSet) (by
      intro i hi
      obtain ⟨b,hbi⟩ := hf.2.1 i hi
      obtain ⟨v,hv⟩ := Z.diff c b
      refine ⟨v,⟨(hs v).mpr ((hb i b hbi).diff hv),b,hbi,hv⟩,?_⟩
      rintro t ⟨_,b',hbi',ht⟩
      have eq : b' = b := hf.2.2 i _ _ hbi' hbi
      subst b'
      exact Z.ext fun x => (ht x).trans (hv x).symm)
  change ∀ i v, Get g i v → ∃ b, Get f i b ∧ DiffSet v c b at he
  have inc : Increasing g := by
    intro i j v t hij hi hj x hx
    obtain ⟨b,hbi,hv⟩ := he i v hi
    obtain ⟨b',hbj,ht⟩ := he j t hj
    obtain ⟨hxc,hxb⟩ := (hv x).mp hx
    exact (ht x).mpr ⟨hxc,fun h => hxb (hdec i j b b' hij hbi hbj x h)⟩
  obtain ⟨u,hu⟩ := Z.collect hg.1
  have comp : DiffSet a c u := by
    intro x
    rw [ha x,hu x]
    constructor
    · rintro ⟨hxc,h⟩
      refine ⟨hxc,?_⟩
      rintro ⟨i,v,hi,hiv,hx⟩
      obtain ⟨b,hbi,hv⟩ := he i v hiv
      exact ((hv x).mp hx).2 (h i b hi hbi)
    · rintro ⟨hxc,hxu⟩
      refine ⟨hxc,fun i b hi hbi => ?_⟩
      by_contra hxb
      obtain ⟨v,hiv⟩ := hg.total hi
      obtain ⟨b',hbi',hv⟩ := he i v hiv
      have eq := hf.2.2 i _ _ hbi' hbi
      subst b'
      exact hxu ⟨i,v,hi,hiv,(hv x).mpr ⟨hxc,hxb⟩⟩
  obtain ⟨i,v,e,hiv,_,herr,hbe,budget⟩ := exhaustion_budget Z hw hm hg.1
    (fun _ _ h => (hs _).mp (hg.range h)) inc hu hd
  obtain ⟨b,hbi,hv⟩ := he i v hiv
  have hbor := hb i b hbi
  have sub : Sub e b := by
    intro x hx
    obtain ⟨hxu,hxv⟩ := (herr x).mp hx
    obtain ⟨j,t,_,hjt,hxt⟩ := (hu x).mp hxu
    have hxc := ((hs _).mp (hg.range hjt)).1 x hxt
    exact Classical.byContradiction fun hxb => hxv ((hv x).mpr ⟨hxc,hxb⟩)
  have gap : DiffSet a b e := by
    intro x
    constructor
    · intro hx
      exact ⟨((ha x).mp hx).2 i b (hf.domain hbi) hbi,
        fun h => ((comp x).mp hx).2 ((herr x).mp h).1⟩
    · rintro ⟨hxb,hxe⟩
      exact (comp x).mpr ⟨hbor.1 x hxb,fun hxu =>
        hxe ((herr x).mpr ⟨hxu,fun hxv => ((hv x).mp hxv).2 hxb⟩)⟩
  obtain ⟨r,her,hbr⟩ := matching_of_null_gap Z hw hm hbe hbor sub gap hn
  obtain ⟨t,hbt,ht⟩ := hpos i b hbi
  obtain ⟨_,_,hmap,_⟩ := hm
  exact budget o ho ⟨r,her,hmap.2.2 b t r hbt hbr ▸ ht⟩

#check inter_nonnull
#print axioms inter_nonnull
end IU.SmallTests.DMeasure
