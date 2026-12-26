import IU892DPasteHulls

/-! Internal Baire pasting over the cylinder basis. All indices, words,
codes and subsets in this file belong to the same membership model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Paste
universe u
variable {M : Type u} [L.Structure M]
variable {w c W J A s b y i j k n x : M}

theorem vacant (Z : ZF M) (c w : M) : ∃ z, EmptySet z ∧ MeagerIn z c w := by
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨v,hv⟩ := Z.power c
  have hs : Sub z c := fun x h => (hz x h).elim
  obtain ⟨f,hf,he⟩ := Z.makeMap w v (fun e => e sndV = e (par z))
    (by apply D.eq) (fun _ _ => ⟨z,⟨(hv z).mpr hs,rfl⟩,fun _ h => h.2⟩)
  refine ⟨z,hz,hs,f,hf.1,?_,fun x h => (hz x h).elim⟩
  intro i b hb
  have eq : b = z := he i b hb
  subst b
  exact ⟨hs,fun s h => ⟨s,h,fun _ h' => h',fun x hx => (hz x hx).elim⟩⟩

theorem join_meager (Z : ZF M) {d : M} (ha : MeagerIn A c w) (hb : MeagerIn b c w)
    (hd : JoinSet d A b) : MeagerIn d c w := by
  obtain ⟨hA,F,hF,nF,cF⟩ := ha
  obtain ⟨hb,G,hG,nG,cG⟩ := hb
  obtain ⟨v,hv⟩ := Z.power c
  obtain ⟨f,hf,he⟩ := Z.makeMap w v (fun e =>
    ∃ p q, Get (e (par F)) (e fstV) p ∧ Get (e (par G)) (e fstV) q ∧ JoinSet (e sndV) p q)
    (by
      apply D.ex; apply D.ex; apply D.conj; apply D.Get
      apply D.conj; apply D.Get; apply D.JoinSet)
    (by
      intro i hi
      obtain ⟨p,hp⟩ := hF.2.1 i hi
      obtain ⟨q,hq⟩ := hG.2.1 i hi
      obtain ⟨t,ht⟩ := Z.join p q
      refine ⟨t,⟨(hv t).mpr ((nF i p hp).join (nG i q hq) ht).1,p,q,hp,hq,ht⟩,?_⟩
      rintro t' ⟨_,p',q',hp',hq',ht'⟩
      have ep := hF.2.2 _ _ _ hp' hp
      have eq := hG.2.2 _ _ _ hq' hq
      subst p'; subst q'
      exact Z.ext fun x => (ht' x).trans (ht x).symm)
  change ∀ i t, Get f i t → ∃ p q, Get F i p ∧ Get G i q ∧ JoinSet t p q at he
  refine ⟨fun x hx => ((hd x).mp hx).elim (hA x) (hb x),f,hf.1,?_,?_⟩
  · intro i t ht
    obtain ⟨p,q,hp,hq,hj⟩ := he i t ht
    exact (nF i p hp).join (nG i q hq) hj
  · intro x hx
    rcases (hd x).mp hx with ha | hb
    · obtain ⟨i,p,hp,hx⟩ := cF x ha
      obtain ⟨t,ht⟩ := hf.total (hF.domain hp)
      obtain ⟨p',q,hp',_,hj⟩ := he i t ht
      have ep := hF.2.2 _ _ _ hp' hp
      subst p'
      exact ⟨i,t,ht,(hj x).mpr (.inl hx)⟩
    · obtain ⟨i,q,hq,hx⟩ := cG x hb
      obtain ⟨t,ht⟩ := hf.total (hG.domain hq)
      obtain ⟨p,q',_,hq',hj⟩ := he i t ht
      have eq := hG.2.2 _ _ _ hq' hq
      subst q'
      exact ⟨i,t,ht,(hj x).mpr (.inr hx)⟩

/-- The k-th entry of the combined sequence is the n-th closed hull
of the i-th chosen real, for the pair (i,n) indexed by k. -/
def Flat (J W g c k b : M) : Prop :=
  ∃ i n y, PairAt J k i n ∧ Get g i y ∧ Row J W y n c b

theorem dFlat {α : Type*} (J W g c k b : α) :
    D fun e : α → M => Flat (e J) (e W) (e g) (e c) (e k) (e b) := by
  unfold Flat
  apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply dPairAt; apply D.conj; apply D.Get; apply dRow

theorem flatten (Z : ZF M) (hJ : ListsPairs J w) {g : M} (hg : MapTo g w c)
    (hcodes : ∀ i y, Get g i y → Valid J W y c w) :
    ∃ m, MeagerIn m c w ∧ ∀ i y, Get g i y → ∀ x, Inside J W y c w x → x ∈ₘ m := by
  obtain ⟨v,hv⟩ := Z.power c
  have total (k : M) (hk : k ∈ₘ w) : ∃! b, b ∈ₘ v ∧ Flat J W g c k b := by
    obtain ⟨i,n,hi,hn,hp⟩ := hJ.read hk
    obtain ⟨y,hy⟩ := hg.total hi
    obtain ⟨b,hb,hnow⟩ := hcodes i y hy n hn
    refine ⟨b,⟨(hv b).mpr hnow.1,i,n,y,hp,hy,hb⟩,?_⟩
    rintro b' ⟨_,i',n',y',hp',hy',hb'⟩
    obtain ⟨rfl,rfl⟩ := hp.unique hp' hJ
    have ey := hg.single hy' hy
    subst y'
    exact Z.ext fun x => (hb' x).trans (hb x).symm
  obtain ⟨F,hF,he⟩ := Z.makeMap w v
    (fun e => Flat (e (par J)) (e (par W)) (e (par g)) (e (par c)) (e fstV) (e sndV))
    (by apply dFlat) total
  change ∀ k b, Get F k b → Flat J W g c k b at he
  obtain ⟨m,hm⟩ := Z.cut c (fun e => ∃ k b, Get (e (param F)) k b ∧ e arg ∈ₘ b)
    (by apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.atom)
  change ∀ x, x ∈ₘ m ↔ x ∈ₘ c ∧ ∃ k b, Get F k b ∧ x ∈ₘ b at hm
  refine ⟨m,⟨fun x hx => ((hm x).mp hx).1,F,hF.1,?_,fun x hx => ((hm x).mp hx).2⟩,?_⟩
  · intro k b hb
    obtain ⟨i,n,y,hp,hy,hr⟩ := he k b hb
    obtain ⟨i',n',_,hn,hp'⟩ := hJ.read (hF.1.domain hb)
    obtain ⟨rfl,rfl⟩ := hp.unique hp' hJ
    obtain ⟨d,hd,hnow⟩ := hcodes i y hy n hn
    have ed : b = d := Z.ext fun x => (hr x).trans (hd x).symm
    exact ed.symm ▸ hnow
  · rintro i y hy x ⟨n,hn,hx⟩
    obtain ⟨k,hp⟩ := hJ.hit Z (hg.1.domain hy) hn
    obtain ⟨p,hk,_⟩ := id hp
    obtain ⟨b,hb⟩ := hF.total (hJ.1.domain hk)
    obtain ⟨i',n',y',hp',hy',hr⟩ := he k b hb
    obtain ⟨rfl,rfl⟩ := hp.unique hp' hJ
    have ey := hg.single hy' hy
    subst y'
    exact (hm x).mpr ⟨hx.1,k,b,hb,(hr x).mpr hx⟩

#check flatten
#print axioms vacant
#print axioms join_meager
#print axioms dFlat
#print axioms flatten
end IU.SmallTests.Paste
