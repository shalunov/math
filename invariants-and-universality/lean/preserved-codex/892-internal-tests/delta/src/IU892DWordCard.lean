import IU892MCategory
import IU892DMeasureNat
import IU892DPairAppend

/-! Count the internal binary words at each internal level. The two
tags in the model's sum k + k are exactly the final digits 0 and 1. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
open Pairing
variable {w b n m k l H G z : M}

theorem empty_word_card (Z : ZF M) (hw : Omega w) (hz : EmptySet z)
    (hH : PowerOf H z b) : ∃ k, k ∈ₘ w ∧ CardAs k H := by
  obtain ⟨o,ho,how⟩ := Z.one hw
  have hone := ho.single hz Z
  have hzH := (hH z).mpr (hz.map b)
  have uniq (y : M) (hy : y ∈ₘ H) : y = z :=
    Z.mapExt ((hH y).mp hy).1 (hz.map b).1 (fun i hi => (hz i hi).elim)
  obtain ⟨f,hf,_⟩ := Z.makeMap o H (fun e => e sndV = e (par z))
    (by apply D.eq) (fun _ _ => ⟨z,⟨hzH,rfl⟩,fun _ h => h.2⟩)
  refine ⟨o,how,f,hf,?_,?_⟩
  · intro i j a hi hj
    exact ((hone i).mp (hf.1.domain hi)).trans ((hone j).mp (hf.1.domain hj)).symm
  · intro y hy
    obtain ⟨a,ha⟩ := hf.total ((hone z).mpr rfl)
    have e := (uniq a (hf.range ha)).trans (uniq y hy).symm
    exact ⟨z,e ▸ ha⟩

theorem binary_tags (Z : ZF M) (hb : Binary b) (h : SumNat l k k) :
    ∃ t, ProductOf t b k ∧ CardAs l t := by
  obtain ⟨z,o,u,a,v,t,f,hz,ho,hu,ha,hv,ht,hf,hfi,hfo⟩ := h
  obtain ⟨z',o',hz',ho',hbo⟩ := hb
  have ez := Z.uniqEmpty hz' hz
  subst z'
  have eo : o' = o := Z.ext fun x => (ho' x).trans (ho x).symm
  subst o'
  refine ⟨t,?_,f,hf,hfi,hfo⟩
  intro p
  rw [ht p]
  constructor
  · rintro (h|h)
    · obtain ⟨d,i,hd,hi,hp⟩ := (ha p).mp h
      exact ⟨d,i,(hbo d).mpr (.inl hd),hi,hp⟩
    · obtain ⟨d,i,hd,hi,hp⟩ := (hv p).mp h
      exact ⟨d,i,(hbo d).mpr (.inr ((hu d).mp hd)),hi,hp⟩
  · rintro ⟨d,i,hd,hi,hp⟩
    rcases (hbo d).mp hd with h | h
    · exact .inl (ha.get h hi hp)
    · exact .inr (hv.get ((hu d).mpr h) hi hp)

theorem word_card_step (Z : ZF M) (hb : Binary b) (hm : Succ m n)
    (hG : PowerOf G n b) (hH : PowerOf H m b) (hk : CardAs k G) (hl : SumNat l k k) :
    CardAs l H := by
  obtain ⟨t,ht,g,hg,hgi,hgo⟩ := binary_tags Z hb hl
  obtain ⟨f,hf,hfi,hfo⟩ := hk
  obtain ⟨r,hr,he⟩ := Z.makeMap l H (fun e => ∃ p d i x,
    Get (e (par g)) (e fstV) p ∧ OP p d i ∧ Get (e (par f)) i x ∧
    Extend (e sndV) x (e (par n)) d) (by
      apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.Get
      apply D.conj; apply D.OP; apply D.conj; apply D.Get; apply extendD) (by
      intro j hj
      obtain ⟨p,hp⟩ := hg.total hj
      obtain ⟨d,i,hd,hi,hop⟩ := (ht p).mp (hg.range hp)
      obtain ⟨x,hx⟩ := hf.total hi
      obtain ⟨y,hy⟩ := extend Z x n d
      have hmy := extend_map Z ((hG x).mp (hf.range hx)) hd hm hy
      refine ⟨y,⟨(hH y).mpr hmy,p,d,i,x,hp,hop,hx,hy⟩,?_⟩
      rintro y' ⟨_,p',d',i',x',hp',hop',hx',hy'⟩
      have ep := hg.single hp' hp
      subst p'
      obtain ⟨ed,ei⟩ := hop'.inj hop
      subst d' i'
      have ex := hf.single hx' hx
      subst x'
      exact Z.ext fun q => (hy' q).trans (hy q).symm)
  change ∀ j y, Get r j y → ∃ p d i x,
    Get g j p ∧ OP p d i ∧ Get f i x ∧ Extend y x n d at he
  refine ⟨r,hr,?_,?_⟩
  · intro j j' y hj hj'
    obtain ⟨p,d,i,x,hp,hop,hx,hy⟩ := he j y hj
    obtain ⟨p',d',i',x',hp',hop',hx',hy'⟩ := he j' y hj'
    have hmy := (hH y).mp (hr.range hj)
    obtain ⟨q,hq⟩ := Z.op n d
    obtain ⟨q',hq'⟩ := Z.op n d'
    have ed : d' = d := hmy.single ⟨q',hq',(hy' q').mpr (.inr hq')⟩
      ⟨q,hq,(hy q).mpr (.inr hq)⟩
    subst d'
    have hxg := ((hG _).mp (hf.range hx)).1
    have hxg' := ((hG _).mp (hf.range hx')).1
    have hxy : Sub x y := fun s hs => (hy s).mpr (.inl hs)
    have hxy' : Sub x' y := fun s hs => (hy' s).mpr (.inl hs)
    have ex : x' = x := Z.ext fun s =>
      ⟨prefixes_sub Z hxg' hxg hmy.1.2.2 hxy' hxy (fun _ h => h) s,
       prefixes_sub Z hxg hxg' hmy.1.2.2 hxy hxy' (fun _ h => h) s⟩
    subst x'
    have ei := hfi _ _ _ hx' hx
    subst i'
    exact hgi _ _ _ hp (Z.uniqOp hop' hop ▸ hp')
  · intro y hy
    obtain ⟨x,d,hx,hd,hey⟩ := unextend Z ((hH y).mp hy) hm
    obtain ⟨i,hi⟩ := hfo x ((hG x).mpr hx)
    obtain ⟨p,hp⟩ := Z.op d i
    obtain ⟨j,hj⟩ := hgo p (ht.get hd (hf.1.domain hi) hp)
    obtain ⟨v,hv⟩ := hr.total (hg.1.domain hj)
    obtain ⟨p',d',i',x',hp',hop',hx',hev⟩ := he _ _ hv
    have ep := hg.single hp' hj
    subst p'
    obtain ⟨ed,ei⟩ := hop'.inj hp
    subst d' i'
    have ex := hf.single hx' hi
    subst x'
    have ev : v = y := Z.ext fun s => (hev s).trans (hey s).symm
    exact ⟨j,ev ▸ hv⟩

theorem word_card (Z : ZF M) (hw : Omega w) (hb : Binary b) (hn : n ∈ₘ w)
    (hH : PowerOf H n b) : ∃ k, k ∈ₘ w ∧ CardAs k H := by
  refine hw.induct Z (fun e => ∀ X, PowerOf X (e arg) (e (param b)) →
    ∃ k, k ∈ₘ e (param w) ∧ CardAs k X)
    (by apply D.all; apply D.imp; apply D.PowerOf; apply D.ex
        apply D.conj; apply D.atom; apply D.CardAs) ?_ ?_ n hn H hH
  · exact fun _ hz _ h => empty_word_card Z hw hz h
  · intro i j _ hj ih X hX
    obtain ⟨G,hG⟩ := Z.maps i b
    obtain ⟨k,hk,hcard⟩ := ih G hG
    obtain ⟨l,hl,hsum⟩ := SumNat.existsIn Z hw hk hk
    exact ⟨l,hl,word_card_step Z hb hj hG hX hcard hsum⟩

#check empty_word_card
#check binary_tags
#check word_card_step
#check word_card
#print axioms empty_word_card
#print axioms binary_tags
#print axioms word_card_step
#print axioms word_card
end DMeasure
end IU.SmallTests
