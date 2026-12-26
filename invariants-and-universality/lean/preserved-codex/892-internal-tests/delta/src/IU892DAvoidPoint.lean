import IU892DAvoidIndex

/-! Pick one point of the prescribed cylinder at which all limits hold
and no accepting position has a meager section in the cylinder. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Avoid
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q : M}

/-- The carrier read at (x,y) may in particular be the actual child
tuple at a good prefix. A single y works for every internal index. -/
theorem point (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hA : BankAt A w) (hs : Word s w) (hU : Cylinder U s c) (hz : EmptySet z)
    (u : M) (good : ∃ e, MeagerIn e c w ∧ ∀ y, y ∈ₘ c → ¬ y ∈ₘ e →
      ∃ r, HasBoth t x y r ∧ LimitAt A r w) :
    ∃ y r, y ∈ₘ U ∧ HasBoth t x y r ∧ LimitAt A r w ∧
      ∀ j k i l E, ListAt A j k l → Get l i E → r ∈ₘ E → NonmeagerTest z t u E x U c w := by
  obtain ⟨e,he,hgood⟩ := good
  obtain ⟨m,hm,hcov⟩ := meager_sections Z hw ad hc hA z t u x U
  obtain ⟨d,hd⟩ := Z.join e m
  obtain ⟨y,hy,hsy,hny⟩ := cantor_baire_ZF Z hw hc hs (Paste.join_meager Z he hm hd)
  have hyU := (hU y).mpr ⟨hy,hsy⟩
  obtain ⟨r,hr,hlim⟩ := hgood y hy (fun h => hny ((hd y).mpr (.inl h)))
  refine ⟨y,r,hyU,hr,hlim,fun j k i l E hl hE hre => ?_⟩
  obtain ⟨b,hb⟩ := Z.test_section z t u E x U
  refine ⟨b,hb,fun h => hny ((hd y).mpr (.inr ?_))⟩
  exact hcov j k i l E b hl hE hb h y ((hb y).mpr ⟨hyU,r,hr,.inl ⟨hz,hre⟩⟩)

theorem projection (Z : ZF M) (x c : M) :
    ∃ t, ∀ y r, y ∈ₘ c → (HasBoth t x y r ↔ r = y) := by
  obtain ⟨a,ha⟩ := Z.sing x
  obtain ⟨p,hp⟩ := Z.product a c
  obtain ⟨q,hq⟩ := Z.product p c
  obtain ⟨t,_,ht⟩ := Z.relation hq (fun e => OP (e fstV) (e (par x)) (e sndV)) (by apply D.OP)
  change ∀ b r, Get t b r ↔ b ∈ₘ p ∧ r ∈ₘ c ∧ OP b x r at ht
  refine ⟨t,fun y r hy => ?_⟩
  constructor
  · rintro ⟨b,hb,h⟩
    exact (((ht b r).mp h).2.2.inj hb).2
  · rintro rfl
    obtain ⟨b,hb⟩ := Z.op x r
    exact ⟨b,hb,(ht b r).mpr ⟨hp.get ((ha x).mpr rfl) hy hb,hy,hb⟩⟩

#check point
#print axioms point
#print axioms projection
end IU.SmallTests.Avoid

namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M] {A U s c w : M}

/-- Specialization to a bank whose entries are the acceptance sets
on the remaining real variable. The section tested here is U ∩ E. -/
theorem category_avoid (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hA : BankAt A w) (hs : Word s w) (hU : Cylinder U s c)
    (good : ∃ e, MeagerIn e c w ∧ ∀ y, y ∈ₘ c → ¬ y ∈ₘ e → LimitAt A y w) :
    ∃ y, y ∈ₘ U ∧ LimitAt A y w ∧ ∀ j k i l E, ListAt A j k l → Get l i E →
      y ∈ₘ E → ∃ b, (∀ v, v ∈ₘ b ↔ v ∈ₘ U ∧ v ∈ₘ E) ∧ ¬ MeagerIn b c w := by
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨t,ht⟩ := Avoid.projection Z z c
  obtain ⟨e,he,hgood⟩ := good
  obtain ⟨y,r,hy,hr,hlim,hn⟩ := Avoid.point Z hw ad hc hA hs hU hz z
    (x := z) (t := t) ⟨e,he,fun v hv h => ⟨v,(ht v v hv).mpr rfl,hgood v hv h⟩⟩
  have er := (ht y r ((hU y).mp hy).1).mp hr
  subst r
  refine ⟨y,hy,hlim,fun j k i l E hl hE hye => ?_⟩
  obtain ⟨b,hb,hm⟩ := hn j k i l E hl hE hye
  refine ⟨b,fun v => (hb v).trans ?_,hm⟩
  constructor
  · rintro ⟨hv,a,ha,⟨_,haE⟩|⟨h,_⟩⟩
    · exact ⟨hv,(ht v a ((hU v).mp hv).1).mp ha ▸ haE⟩
    · exact (h hz).elim
  · rintro ⟨hv,hve⟩
    exact ⟨hv,v,(ht v v ((hU v).mp hv).1).mpr rfl,.inl ⟨hz,hve⟩⟩

theorem category_avoid_of_hits (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hA : BankAt A w) (hs : Word s w) (hU : Cylinder U s c) {G : M}
    (hG : Sub G c) (h : HitsEveryWord G c w) (hlim : ∀ y, y ∈ₘ G → LimitAt A y w) :
    ∃ y, y ∈ₘ U ∧ LimitAt A y w ∧ ∀ j k i l E, ListAt A j k l → Get l i E →
      y ∈ₘ E → ∃ b, (∀ v, v ∈ₘ b ↔ v ∈ₘ U ∧ v ∈ₘ E) ∧ ¬ MeagerIn b c w := by
  obtain ⟨e,he,hd⟩ := all_word_test_capture Z hw ad hc hG h
  refine category_avoid Z hw ad hc hA hs hU ⟨e,he,fun y hy hny => hlim y ?_⟩
  by_contra hn
  exact hny ((hd y).mpr ⟨hy,hn⟩)

#check category_avoid
#check category_avoid_of_hits
#print axioms category_avoid
#print axioms category_avoid_of_hits
end IU.SmallTests
