import IU892MLists

/-! Line 1411, empty prefix. Extract one actual level and one accepted
list position per budget using the internal countable choice theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w n a c A P x j r : M}

theorem Omega.closed (Z : ZF M) (hw : Omega w) (hn : n ∈ₘ w) : Sub n w := by
  refine hw.induct Z (fun e => Sub (e arg) (e (param w))) (by apply D.sub)
    (fun _ hz i hi => (hz i hi).elim) ?_ n hn
  intro i k hi hk ih t ht
  rcases (hk t).mp ht with h | rfl
  · exact ih t h
  · exact hi

theorem choose_naturals (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hA : ∀ i, i ∈ₘ w → ∃ y, y ∈ₘ w ∧ Get A i y) :
    ∃ f, MapTo f w w ∧ ∀ i y, Get f i y → Get A i y := by
  obtain ⟨z,_,hzw⟩ := hw.1.1
  obtain ⟨R,hR⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w R
  obtain ⟨B,_,hB⟩ := Z.relation hp (fun e => ∃ k, Get (e sndV) (e (par z)) k ∧
    Get (e (par A)) (e fstV) k)
    (by apply D.ex; apply D.conj; apply D.Get; apply D.Get)
  change ∀ i f, Get B i f ↔ i ∈ₘ w ∧ f ∈ₘ R ∧ ∃ k, Get f z k ∧ Get A i k at hB
  have h (i : M) (hi : i ∈ₘ w) : ∃ f, f ∈ₘ R ∧ Get B i f := by
    obtain ⟨y,hy,he⟩ := hA i hi
    obtain ⟨f,⟨hf,hc⟩,_⟩ := Z.constScript hy
    have hr := (hR f).mpr hf
    exact ⟨f,hr,(hB i f).mpr ⟨hi,hr,y,hc z hzw,he⟩⟩
  obtain ⟨F,hF,hsel⟩ := choose_streams Z hw ad hR h
  obtain ⟨g,hg,he⟩ := Z.makeMap w w (fun e => ∃ f, Get (e (par F)) (e fstV) f ∧
    Get f (e (par z)) (e sndV)) (by apply D.ex; apply D.conj; apply D.Get; apply D.Get)
    (by
      intro i hi
      obtain ⟨f,hf⟩ := hF.total hi
      have hh := (hR f).mp (hF.range hf)
      obtain ⟨y,hy⟩ := hh.total hzw
      refine ⟨y,⟨hh.range hy,f,hf,hy⟩,?_⟩
      rintro y' ⟨_,f',hf',hy'⟩
      have eq : f' = f := hF.single hf' hf
      subst f'
      exact hh.single hy' hy)
  refine ⟨g,hg,fun i y hy => ?_⟩
  obtain ⟨f,hf,hfy⟩ := he i y hy
  obtain ⟨_,hr,k,hk,hak⟩ := (hB i f).mp (hsel i f hf)
  have eq : k = y := ((hR f).mp hr).single hk hfy
  exact eq ▸ hak

theorem LimitAt.hit (Z : ZF M) (hw : Omega w) (hb : BankAt A w)
    (hx : LimitAt A x w) (hj : j ∈ₘ w) :
    ∃ k i, k ∈ₘ w ∧ i ∈ₘ w ∧ Hits A x j k i := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨o,ho,how⟩ := Z.one hw
  have hzo := (ho.single hz Z z).mpr rfl
  obtain ⟨k,hk,h⟩ := hx j z o hj ⟨hzw,how,z,hzo⟩ hzo
  obtain ⟨s,hs,a,r,b,_,ha,_,⟨f,hf,_⟩,hlt⟩ := h k hk (.inl rfl)
  obtain ⟨p,hp⟩ := hlt.positive
  obtain ⟨i,hi⟩ := hf.total hp
  obtain ⟨E,he,hm⟩ := (ha i).mp (hf.range hi)
  obtain ⟨l,hl,_,hg⟩ := hb.2.2 j k s hs
  exact ⟨k,i,hk,hw.closed Z hl _ (hg.domain he),s,E,hs,he,hm⟩

theorem LimitAt.select (Z : ZF M) (hw : Omega w) (ad : AD w) (hb : BankAt A w)
    (hx : LimitAt A x w) :
    ∃ g h, Picks A g h w ∧ ∀ j k i, Get g j k → Get h j i → Hits A x j k i := by
  obtain ⟨p,hp⟩ := Z.product w w
  obtain ⟨K,_,hK⟩ := Z.relation hp (fun e =>
    ∃ i, i ∈ₘ e (par w) ∧ Hits (e (par A)) (e (par x)) (e fstV) (e sndV) i)
    (by apply D.ex; apply D.conj; apply D.atom; apply D.Hits)
  change ∀ j k, Get K j k ↔ j ∈ₘ w ∧ k ∈ₘ w ∧ ∃ i, i ∈ₘ w ∧ Hits A x j k i at hK
  obtain ⟨g,hg,he⟩ := choose_naturals Z hw ad (A := K) (by
    intro j hj
    obtain ⟨k,i,hk,hi,h⟩ := hx.hit Z hw hb hj
    exact ⟨k,hk,(hK j k).mpr ⟨hj,hk,i,hi,h⟩⟩)
  obtain ⟨I,_,hI⟩ := Z.relation hp (fun e =>
    ∃ k, Get (e (par g)) (e fstV) k ∧ Hits (e (par A)) (e (par x)) (e fstV) k (e sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.Hits)
  change ∀ j i, Get I j i ↔ j ∈ₘ w ∧ i ∈ₘ w ∧ ∃ k, Get g j k ∧ Hits A x j k i at hI
  obtain ⟨h,hh,hi⟩ := choose_naturals Z hw ad (A := I) (by
    intro j hj
    obtain ⟨k,hk⟩ := hg.total hj
    obtain ⟨_,_,i,him,e⟩ := (hK j k).mp (he j k hk)
    exact ⟨i,him,(hI j i).mpr ⟨hj,him,k,hk,e⟩⟩)
  have hits (j k i : M) (jkg : Get g j k) (jih : Get h j i) : Hits A x j k i := by
    obtain ⟨_,_,l,hl,e⟩ := (hI j i).mp (hi j i jih)
    exact hg.single hl jkg ▸ e
  refine ⟨g,h,⟨hg,hh,?_⟩,hits⟩
  intro j k i hk hji
  obtain ⟨s,E,hs,he',_⟩ := hits j k i hk hji
  exact ⟨s,E,hs,he'⟩

theorem empty_select (Z : ZF M) (hw : Omega w) (ad : AD w) (hn : EmptySet n)
    (P c : M) : SelectAt P n c w := by
  rintro A hb ⟨a,ha,h⟩
  have lim := (h n (hn.map c)).mp ((large_empty Z hn).mp ha)
  obtain ⟨g,f,hpick,hits⟩ := lim.select Z hw ad hb
  obtain ⟨d,hd⟩ := Z.maps n c
  obtain ⟨s,hs⟩ := Z.cut d (fun e => ChosenAt (e (param A)) (e (param g)) (e (param f))
    (e arg) (e (param w))) (by apply D.ChosenAt)
  refine ⟨g,f,hpick,s,(large_empty Z hn).mpr ?_,fun x hx =>
    (hs x).trans ⟨And.right,fun he => ⟨(hd x).mpr hx,he⟩⟩⟩
  obtain ⟨j,_,hj⟩ := hw.1.1
  obtain ⟨k,hk⟩ := hpick.1.total hj
  obtain ⟨i,hi⟩ := hpick.2.1.total hj
  exact (hs n).mpr ⟨(hd n).mpr (hn.map c),j,k,i,hj,hk,hi,hits j k i hk hi⟩

#check empty_select
#check LimitAt.select
#print axioms empty_select
#print axioms LimitAt.select
end IU.SmallTests
