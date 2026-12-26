import IU892MWords

/-! Lines 1417–1423 and 1449–1450. The actual last category implication
for an internal set having the Baire property. The proof constructs
a single internal meager exception set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w a b c d p : M}

theorem MeagerIn.down (h : MeagerIn a c w) (hba : Sub b a) : MeagerIn b c w := by
  obtain ⟨ha,f,hf,he,hcov⟩ := h
  exact ⟨fun x hx => ha x (hba x hx),f,hf,he,fun x hx => hcov x (hba x hx)⟩

theorem Nowhere.join (ha : Nowhere a c w) (hb : Nowhere b c w) (hd : JoinSet d a b) :
    Nowhere d c w := by
  refine ⟨fun x h => ((hd x).mp h).elim (ha.1 x) (hb.1 x),fun s hs => ?_⟩
  obtain ⟨t,ht,hst,he⟩ := ha.2 s hs
  obtain ⟨u,hu,htu,hf⟩ := hb.2 t ht
  refine ⟨u,hu,fun i hi => htu i (hst i hi),fun x hx hux => ?_⟩
  rcases (hd x).mp hx with h | h
  · exact he x h (fun i hi => hux i (htu i hi))
  · exact hf x h hux

theorem MeagerIn.add_nowhere (Z : ZF M) (hw : Omega w) (ha : MeagerIn a c w)
    (hb : Nowhere b c w) (hd : JoinSet d a b) : MeagerIn d c w := by
  obtain ⟨hac,F,hF,hnow,hcov⟩ := ha
  obtain ⟨v,hv⟩ := Z.power c
  obtain ⟨g,hg,he⟩ := Z.makeMap w v (fun e =>
    ∃ s, Get (e (par F)) (e fstV) s ∧ JoinSet (e sndV) s (e (par b)))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.JoinSet)
    (by
      intro i hi
      obtain ⟨s,hs⟩ := hF.2.1 i hi
      obtain ⟨t,ht⟩ := Z.join s b
      refine ⟨t,⟨(hv t).mpr ((hnow i s hs).join hb ht).1,s,hs,ht⟩,?_⟩
      rintro t' ⟨_,s',hs',ht'⟩
      have e : s' = s := hF.2.2 _ _ _ hs' hs
      subst s'
      exact Z.ext fun x => (ht' x).trans (ht x).symm)
  change ∀ i t, Get g i t → ∃ s, Get F i s ∧ JoinSet t s b at he
  refine ⟨fun x hx => ((hd x).mp hx).elim (hac x) (hb.1 x),g,hg.1,?_,?_⟩
  · intro i t ht
    obtain ⟨s,hs,h⟩ := he i t ht
    exact (hnow i s hs).join hb h
  · intro x hx
    rcases (hd x).mp hx with hxa | hxb
    · obtain ⟨i,s,hs,hxs⟩ := hcov x hxa
      obtain ⟨t,ht⟩ := hg.total (hF.domain hs)
      obtain ⟨q,hq,he'⟩ := he i t ht
      have eq := hF.2.2 _ _ _ hq hs
      subst q
      exact ⟨i,t,ht,(he' x).mpr (.inl hxs)⟩
    · obtain ⟨i,_,hi⟩ := hw.1.1
      obtain ⟨t,ht⟩ := hg.total hi
      obtain ⟨_,_,he'⟩ := he i t ht
      exact ⟨i,t,ht,(he' x).mpr (.inr hxb)⟩

def HitsEveryWord (a c w : M) : Prop :=
  ∀ s, Word s w → ∃ b, Sub b a ∧ (∀ x, x ∈ₘ b → Sub s x) ∧ ¬ MeagerIn b c w

theorem comeager_of_nonmeager_tests (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hbp : BaireIn a c w) (h : HitsEveryWord a c w) :
    ∃ e, MeagerIn e c w ∧ DiffSet e c a := by
  obtain ⟨ha,o,m,ho,hm,he⟩ := hbp
  obtain ⟨r,hr⟩ := Z.diff c o
  have nowhere : Nowhere r c w := by
    refine ⟨fun x hx => ((hr x).mp hx).1,fun s hs => ?_⟩
    obtain ⟨b,hb,hsb,hn⟩ := h s hs
    have hx : ∃ x, x ∈ₘ b ∧ ¬ x ∈ₘ m := by
      by_contra hx'
      exact hn (hm.down (fun x hxb => Classical.byContradiction (fun hxm => hx' ⟨x,hxb,hxm⟩)))
    obtain ⟨x,hxb,hxm⟩ := hx
    obtain ⟨t,ht,htx,hopen⟩ := ho.2 x ((he x hxm).mp (hb x hxb))
    obtain ⟨u,hu,hsu,htu⟩ := common_word Z hw hc (ha x (hb x hxb)) hs ht (hsb x hxb) htx
    refine ⟨u,hu,hsu,fun y hy huy => ?_⟩
    obtain ⟨hyc,hny⟩ := (hr y).mp hy
    exact hny (hopen y hyc (fun i hi => huy i (htu i hi)))
  obtain ⟨d,hd⟩ := Z.join m r
  obtain ⟨e,hde⟩ := Z.diff c a
  refine ⟨e,(hm.add_nowhere Z hw nowhere hd).down ?_,hde⟩
  intro x hx
  obtain ⟨hxc,hna⟩ := (hde x).mp hx
  by_cases hxm : x ∈ₘ m
  · exact (hd x).mpr (.inl hxm)
  · exact (hd x).mpr (.inr ((hr x).mpr ⟨hxc,fun hxo => hna ((he x hxm).mpr hxo)⟩))

#check comeager_of_nonmeager_tests
#print axioms comeager_of_nonmeager_tests
end IU.SmallTests
