import IU892ColorLottery
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

include Z hw in
theorem repeated_words (hJ : ListsPairs J w) :
    ∃ W, ListsWords W w ∧ ∀ m, m ∈ₘ w → ∀ s, Word s w →
      ∃ i, Get W i s ∧ ∀ j k, PairAt J j i k → ¬ j ∈ₘ m := by
  obtain ⟨V,_,_,hV,ev,_⟩ := Pairing.enumerations Z hw
  have words : ListsWords V w := ⟨hV,ev⟩
  obtain ⟨W,hW,g⟩ := build Z w (fun e => ∃ j k,
    PairAt (e (par J)) (e fstV) j k ∧ Get (e (par V)) k (e sndV))
    (by apply D.ex; apply D.ex; apply D.conj; apply dPairAt; apply D.Get)
    (by intro i iw
        obtain ⟨j,k,_,kw,h⟩ := hJ.read iw
        obtain ⟨s,q⟩ := hV.2.1 k kw
        refine ⟨s,⟨j,k,h,q⟩,?_⟩
        rintro a ⟨j',k',h',q'⟩
        obtain ⟨rfl,rfl⟩ := h.unique h' hJ
        exact hV.2.2 _ _ _ q' q)
  change ∀ i s, Get W i s → ∃ j k, PairAt J i j k ∧ Get V k s at g
  have tail : ∀ m, m ∈ₘ w → ∀ s, Word s w →
      ∃ i, Get W i s ∧ ∀ j k, PairAt J j i k → ¬ j ∈ₘ m := by
    intro m mw s hs
    obtain ⟨k,ks⟩ := (words.2 s).mpr hs
    obtain ⟨r,rw,b⟩ := Growth.finite_bound Z hw mw
      (fun e => ∃ i a l, PairAt (e (par J)) (e fstV) i a ∧ PairAt (e (par J)) i (e sndV) l)
      (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply dPairAt; apply dPairAt)
      (by intro j jm
          obtain ⟨i,a,iw,_,p⟩ := hJ.read (hw.closed Z mw j jm)
          obtain ⟨r,l,rw,_,q⟩ := hJ.read iw
          exact ⟨r,rw,i,a,l,p,q⟩)
    obtain ⟨i,q⟩ := hJ.hit Z rw (hV.domain ks)
    obtain ⟨_,f,_⟩ := id q
    obtain ⟨y,e⟩ := hW.2.1 _ (hJ.1.domain f)
    obtain ⟨r',k',u,l⟩ := g _ _ e
    obtain ⟨rfl,rfl⟩ := q.unique u hJ
    refine ⟨i,hV.2.2 _ _ _ l ks ▸ e,?_⟩
    intro j a p jm
    obtain ⟨d,dr,i',a',v,p',z⟩ := b j jm
    obtain ⟨rfl,rfl⟩ := p.unique p' hJ
    obtain ⟨rfl,rfl⟩ := q.unique z hJ
    exact IU823FO.ir (⟨_,rw⟩ : N B) dr
  refine ⟨W,⟨hW,fun s => ⟨?_,?_⟩⟩,tail⟩
  · rintro ⟨i,e⟩
    obtain ⟨_,k,_,p⟩ := g _ _ e
    exact (words.2 s).mp ⟨k,p⟩
  · intro hs
    obtain ⟨i,e,_⟩ := tail _ (0 : N B).ok _ hs
    exact ⟨i,e⟩

#print axioms repeated_words
end IU892Transfer
