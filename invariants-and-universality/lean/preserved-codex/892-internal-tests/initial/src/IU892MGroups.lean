import IU892MTestBank

/-! Lines 1413–1424. The induction hypothesis on the preceding variables
gives a pair of choice streams for each group. Two projections of the
same definable relation select them simultaneously via determinacy.
This does not assume a sequence chosen outside the model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w c n P F A B g h z t u U H : M}

theorem grouped_choices (Z : ZF M) (hw : Omega w) (ad : AD w)
    (ih : SelectAt P n c w) (hF : Graph F w)
    (hb : ∀ m A, Get F m A → BankAt A w)
    (hl : ∀ m A, Get F m A → Limiting P n A c w) :
    ∃ G K, Graph G w ∧ Graph K w ∧
      ∀ m A g h, Get F m A → Get G m g → Get K m h → Selected P n A g h c w := by
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w r
  obtain ⟨a,_,ha⟩ := Z.relation hp (fun e =>
    ∃ A h, Get (e (par F)) (e fstV) A ∧
      Selected (e (par P)) (e (par n)) A (e sndV) h (e (par c)) (e (par w)))
    (by apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.Selected)
  change ∀ m g, Get a m g ↔ m ∈ₘ w ∧ g ∈ₘ r ∧
    ∃ A h, Get F m A ∧ Selected P n A g h c w at ha
  obtain ⟨G,hG,hga⟩ := choose_streams Z hw ad hr (A := a) (by
    intro m hm
    obtain ⟨A,hA⟩ := hF.2.1 m hm
    obtain ⟨g,h,hs⟩ := ih A (hb m A hA) (hl m A hA)
    have hg := (hr g).mpr hs.1.1
    exact ⟨g,hg,(ha m g).mpr ⟨hm,hg,A,h,hA,hs⟩⟩)
  obtain ⟨b,_,hb'⟩ := Z.relation hp (fun e =>
    ∃ A g, Get (e (par F)) (e fstV) A ∧ Get (e (par G)) (e fstV) g ∧
      Selected (e (par P)) (e (par n)) A g (e sndV) (e (par c)) (e (par w)))
    (by
      apply D.ex; apply D.ex; apply D.conj; apply D.Get
      apply D.conj; apply D.Get; apply D.Selected)
  change ∀ m h, Get b m h ↔ m ∈ₘ w ∧ h ∈ₘ r ∧
    ∃ A g, Get F m A ∧ Get G m g ∧ Selected P n A g h c w at hb'
  obtain ⟨K,hK,hkb⟩ := choose_streams Z hw ad hr (A := b) (by
    intro m hm
    obtain ⟨g,hg⟩ := hG.total hm
    obtain ⟨_,_,A,h,hA,hs⟩ := (ha m g).mp (hga m g hg)
    have hh := (hr h).mpr hs.1.2.1
    exact ⟨h,hh,(hb' m h).mpr ⟨hm,hh,A,g,hA,hg,hs⟩⟩)
  refine ⟨G,K,hG.1,hK.1,fun m A g h hA hg hh => ?_⟩
  obtain ⟨_,_,A',g',hA',hg',hs⟩ := (hb' m h).mp (hkb m h hh)
  have e := hF.2.2 _ _ _ hA' hA
  have e' := hG.single hg' hg
  subst A' g'
  exact hs

theorem ReadBank.at_position (read : ReadBank A B z t u U H c w) {j k i E a : M}
    (h₁ : ∃ s, ListAt A j k s ∧ Get s i E)
    (h₂ : ∃ l, ListAt B j k l ∧ Get l i a) :
    AcceptanceSet a z t u E U H c w := by
  obtain ⟨s,⟨f,hf,hs⟩,hE⟩ := h₁
  obtain ⟨l,⟨g,hg,hl⟩,ha⟩ := h₂
  obtain ⟨_,_,_,_,_,h⟩ := (read.2 j f g hf hg).2 k s l hs hl
  exact h i E a hE ha

theorem ReadBank.picks (hA : BankAt A w) (hB : BankAt B w)
    (read : ReadBank A B z t u U H c w) (pick : Picks B g h w) : Picks A g h w := by
  refine ⟨pick.1,pick.2.1,?_⟩
  intro j k i hj hi
  obtain ⟨l,a,⟨q,hq,hl⟩,ha⟩ := pick.2.2 _ _ _ hj hi
  obtain ⟨f,hf⟩ := hA.1.2.1 j (hB.1.domain hq)
  obtain ⟨s,hs⟩ := (hA.2.1 j f hf).2.1 k ((hB.2.1 j q hq).domain hl)
  obtain ⟨_,_,_,hs',hl',_⟩ := (read.2 j f q hf hq).2 k s l hs hl
  obtain ⟨E,hE⟩ := hs'.2.1 i (hl'.domain ha)
  exact ⟨s,E,⟨f,hf,hs⟩,hE⟩

theorem read_chosen (Z : ZF M) (hw : Omega w) (_hH : PowerOf H n c)
    (hA : BankAt A w) (z t u U : M) :
    ∃ B, BankAt B w ∧ ReadBank A B z t u U H c w ∧
      ∀ g h, Selected P n B g h c w → Picks A g h w ∧
        ∃ a, Large P n a c w ∧ ∀ x, MapTo x n c → x ∈ₘ a →
          ∃ j k i s E b, Get g j k ∧ Get h j i ∧ ListAt A j k s ∧ Get s i E ∧
            TestSection b z t u E x U ∧ ¬ MeagerIn b c w := by
  obtain ⟨B,hB,read⟩ := read_bank Z hw hA z t u U H c
  refine ⟨B,hB,read,?_⟩
  rintro g h ⟨pick,a,ha,e⟩
  have pk := read.picks hA hB pick
  refine ⟨pk,a,ha,fun x hx hxa => ?_⟩
  obtain ⟨j,k,i,_,hg,hh,l,b,hl,hb,hxb⟩ := (e x hx).mp hxa
  obtain ⟨s,E,hs,hE⟩ := pk.2.2 _ _ _ hg hh
  have he := read.at_position ⟨s,hs,hE⟩ ⟨l,hl,hb⟩
  obtain ⟨r,hr,hn⟩ := ((he x).mp hxb).2
  exact ⟨j,k,i,s,E,r,hg,hh,hs,hE,hr,hn⟩

#check grouped_choices
#check read_chosen
#print axioms grouped_choices
#print axioms read_chosen
end IU.SmallTests
