import IU892MCategory
import IU892DPowerProduct
import IU892DWordCard
import IU892DScripts

/-! Enumerate all label functions on the original finite domain.
Adjoining one point gives a bijection with the product of the smaller
function space and the unchanged carrier of labels. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {T U G F H P x y f f' g h k t w : M}

theorem adjoin_unique (Z : ZF M) (ht : ∀ i, i ∈ₘ T ↔ i ∈ₘ U ∨ i = x)
    (hg : MapTo g U H) (hf : MapTo f T H) (hf' : MapTo f' T H)
    (hgf : Sub g f) (hgf' : Sub g f') (hxy : Get f x y) (hxy' : Get f' x y) :
    f = f' := by
  apply Z.mapExt hf.1 hf'.1
  intro i hi a b ha hb
  rcases (ht i).mp hi with hi | e
  · obtain ⟨v,hv⟩ := hg.total hi
    exact (hf.single ha (BM.sub_read hgf hv)).trans (hf'.single (BM.sub_read hgf' hv) hb)
  · subst i
    exact (hf.single ha hxy).trans (hf'.single hxy' hb)

theorem adjoin_value (Z : ZF M) (ht : ∀ i, i ∈ₘ T ↔ i ∈ₘ U ∨ i = x)
    (hx : ¬ x ∈ₘ U) (hg : MapTo g U H) (hy : y ∈ₘ H) :
    ∃ f, MapTo f T H ∧ Sub g f ∧ Get f x y := by
  obtain ⟨f,hf,he⟩ := Z.makeMap T H (fun e =>
    Get (e (par g)) (e fstV) (e sndV) ∨ e fstV = e (par x) ∧ e sndV = e (par y))
    (by apply D.disj; apply D.Get; apply D.conj; apply D.eq; apply D.eq) (by
      intro i hi
      change ∃! a, a ∈ₘ H ∧ (Get g i a ∨ i = x ∧ a = y)
      rcases (ht i).mp hi with hi | e
      · obtain ⟨v,hv⟩ := hg.total hi
        refine ⟨v,⟨hg.range hv,.inl hv⟩,?_⟩
        rintro a ⟨_,ha | ⟨e,_⟩⟩
        · exact hg.single ha hv
        · exact (hx (e ▸ hi)).elim
      · subst i
        exact ⟨y,⟨hy,.inr ⟨rfl,rfl⟩⟩,fun _ h =>
          h.2.elim (fun h => (hx (hg.1.domain h)).elim) And.right⟩)
  change ∀ i a, Get f i a → Get g i a ∨ i = x ∧ a = y at he
  refine ⟨f,hf,?_,?_⟩
  · intro p hp
    obtain ⟨i,v,hi,hop⟩ := hg.1.1 p hp
    obtain ⟨a,ha⟩ := hf.total ((ht i).mpr (.inl hi))
    have hga := (he i a ha).resolve_right (fun h => hx (h.1 ▸ hi))
    have e := hg.single hga (show Get g i v from ⟨p,hop,hp⟩)
    subst a
    exact (hop.read Z f).mp ha
  · obtain ⟨a,ha⟩ := hf.total ((ht x).mpr (.inr rfl))
    have e := ((he x a ha).resolve_left (fun h => hx (hg.1.domain h))).2
    exact e ▸ ha

theorem power_card_step (Z : ZF M) (ht : ∀ i, i ∈ₘ T ↔ i ∈ₘ U ∨ i = x)
    (hx : ¬ x ∈ₘ U) (hG : PowerOf G U H) (hF : PowerOf F T H)
    (hP : ProductOf P G H) (hk : CardAs k P) : CardAs k F := by
  obtain ⟨a,ha,hai,hao⟩ := hk
  obtain ⟨r,hr,he⟩ := Z.makeMap k F (fun e => ∃ p g y,
    Get (e (par a)) (e fstV) p ∧ OP p g y ∧ Sub g (e sndV) ∧ Get (e sndV) (e (par x)) y)
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.Get
        apply D.conj; apply D.OP; apply D.conj; apply D.sub; apply D.Get) (by
      intro i hi
      obtain ⟨p,hp⟩ := ha.total hi
      obtain ⟨g,y,hg,hy,hop⟩ := (hP p).mp (ha.range hp)
      have hmg := (hG g).mp hg
      obtain ⟨f,hf,hgf,hxy⟩ := adjoin_value Z ht hx hmg hy
      refine ⟨f,⟨(hF f).mpr hf,p,g,y,hp,hop,hgf,hxy⟩,?_⟩
      rintro f' ⟨hf',p',g',y',hp',hop',hgf',hxy'⟩
      have ep := ha.single hp' hp
      subst p'
      obtain ⟨eg,ey⟩ := hop'.inj hop
      subst g' y'
      exact adjoin_unique Z ht hmg ((hF _).mp hf') hf hgf' hgf hxy' hxy)
  change ∀ i f, Get r i f → ∃ p g y, Get a i p ∧ OP p g y ∧ Sub g f ∧ Get f x y at he
  have component {i p g y : M} (hp : Get a i p) (hop : OP p g y) : MapTo g U H := by
    obtain ⟨g',_,hg',_,hop'⟩ := (hP p).mp (ha.range hp)
    exact (hG g).mp ((hop'.inj hop).1 ▸ hg')
  refine ⟨r,hr,?_,?_⟩
  · intro i j f hi hj
    obtain ⟨p,g,y,hp,hop,hgf,hxy⟩ := he _ _ hi
    obtain ⟨p',g',y',hp',hop',hgf',hxy'⟩ := he _ _ hj
    have hf := (hF f).mp (hr.range hi)
    have ey := hf.single hxy' hxy
    subst y'
    have eg := Z.mapExt (component hp' hop').1 (component hp hop).1
      (fun _ _ _ _ hy hz => hf.single (BM.sub_read hgf' hy) (BM.sub_read hgf hz))
    subst g'
    exact hai _ _ _ hp (Z.uniqOp hop' hop ▸ hp')
  · intro f hf
    have hmf := (hF f).mp hf
    obtain ⟨g,hg,hgf⟩ := BM.restrict_script Z hmf (i := U) (fun i hi => (ht i).mpr (.inl hi))
    obtain ⟨y,hy⟩ := hmf.total ((ht x).mpr (.inr rfl))
    obtain ⟨p,hp⟩ := Z.op g y
    obtain ⟨i,hi⟩ := hao p (hP.get ((hG _).mpr hg) (hmf.range hy) hp)
    obtain ⟨v,hv⟩ := hr.total (ha.1.domain hi)
    obtain ⟨p',g',y',hp',hop',hgv,hy'⟩ := he _ _ hv
    have ep := ha.single hp' hi
    subst p'
    obtain ⟨eg,ey⟩ := hop'.inj hp
    subst g' y'
    have ev := adjoin_unique Z ht hg ((hF _).mp (hr.range hv)) hmf hgv hgf hy' hy
    exact ⟨i,ev ▸ hv⟩

theorem finite_power (Z : ZF M) (hw : Omega w) (ht : t ∈ₘ w) (htc : CardAs t T)
    (hh : h ∈ₘ w) (hhc : CardAs h H) (hF : PowerOf F T H) :
    ∃ n, n ∈ₘ w ∧ CardAs n F := by
  refine hw.induct Z (fun e => ∀ X Y, CardAs (e arg) X → PowerOf Y X (e (param H)) →
    ∃ n, n ∈ₘ e (param w) ∧ CardAs n Y)
    (by apply D.all; apply D.all; apply D.imp; apply D.CardAs; apply D.imp; apply D.PowerOf
        apply D.ex; apply D.conj; apply D.atom; apply D.CardAs) ?_ ?_ t ht T F htc hF
  · exact fun _ hz _ _ hX hY => empty_word_card Z hw (card_empty hz hX) hY
  · intro i j _ hj ih X Y hX hY
    obtain ⟨U,x,hU,hx,he⟩ := card_peel Z hj hX
    obtain ⟨G,hG⟩ := Z.maps U H
    obtain ⟨k,hk,hkg⟩ := ih U G hU hG
    obtain ⟨P,hP⟩ := Z.product G H
    obtain ⟨n,hn,hnp⟩ := product_card Z hw hk hkg hh hhc hP
    exact ⟨n,hn,power_card_step Z he hx hG hY hP hnp⟩

theorem power_card (Z : ZF M) (hw : Omega w) (ht : t ∈ₘ w) (htc : CardAs t T)
    (hh : h ∈ₘ w) (hhp : Positive h) (hhc : CardAs h H) (hF : PowerOf F T H) :
    ∃ n, n ∈ₘ w ∧ Positive n ∧ CardAs n F := by
  obtain ⟨n,hn,hnc⟩ := finite_power Z hw ht htc hh hhc hF
  obtain ⟨i,hi⟩ := hhp
  obtain ⟨a,ha,_⟩ := hhc
  obtain ⟨y,hy⟩ := ha.total hi
  obtain ⟨f,hf,_⟩ := Z.makeMap T H (fun e => e sndV = e (par y))
    (by apply D.eq) (fun _ _ => ⟨y,⟨ha.range hy,rfl⟩,fun _ h => h.2⟩)
  obtain ⟨r,hr,_,hro⟩ := id hnc
  obtain ⟨j,hj⟩ := hro f ((hF _).mpr hf)
  exact ⟨n,hn,⟨j,hr.1.domain hj⟩,hnc⟩

#check power_card_step
#check finite_power
#check power_card
#print axioms adjoin_unique
#print axioms adjoin_value
#print axioms power_card_step
#print axioms finite_power
#print axioms power_card
end DMeasure
end IU.SmallTests
