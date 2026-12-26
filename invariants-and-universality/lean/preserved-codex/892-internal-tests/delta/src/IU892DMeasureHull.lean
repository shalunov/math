import IU892MCategory
import IU892DMeasureNat

/-! Borel sandwich criterion in the internal completion. Matching is
equality of the actual model-valued measures. The exceptional set is
the internally formed difference between the two Borel bounds. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w mu a b c x e r t h i j m n d g : M}

theorem BorelSet.relative_diff (Z : ZF M) (hb : BorelSet b c w) (ha : BorelSet a c w)
    (he : DiffSet e b a) : BorelSet e c w := by
  obtain ⟨v,hv⟩ := Z.diff c b
  obtain ⟨q,hq⟩ := Z.join v a
  refine (BorelSet.join hq (hb.diff hv) ha).diff ?_
  intro y
  rw [he y,hq y,hv y]
  constructor
  · rintro ⟨hyb,hya⟩
    exact ⟨hb.1 _ hyb,fun h => h.elim (fun h' => h'.2 hyb) hya⟩
  · rintro ⟨hyc,hn⟩
    exact ⟨Classical.byContradiction fun h => hn (.inl ⟨hyc,h⟩),fun h => hn (.inr h)⟩

theorem DiffSet.pieces (he : DiffSet e b a) (hab : Sub a b) :
    DisjointIn a e ∧ JoinSet b a e := by
  refine ⟨fun y hya hye => ((he y).mp hye).2 hya,?_⟩
  intro y
  constructor
  · intro h
    by_cases hya : y ∈ₘ a
    · exact .inl hya
    · exact .inr ((he y).mpr ⟨h,hya⟩)
  · exact fun h => h.elim (hab y) (fun h' => ((he y).mp h').1)

theorem null_gap_of_matching (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (ha : BorelSet a c w) (hb : BorelSet b c w) (hab : Sub a b)
    (har : Get mu a r) (hbr : Get mu b r) (he : DiffSet e b a) :
    NullBorel mu e c w := by
  obtain ⟨s,hs,hmap,hcut,_,_,hadd,_⟩ := hm
  have heb := hb.relative_diff Z ha he
  obtain ⟨t,ht⟩ := hmap.2.1 _ ((hs _).mpr heb)
  obtain ⟨hdis,hjoin⟩ := he.pieces hab
  exact ⟨heb,t,ht,(hadd _ _ _ _ _ _ har ht hdis hjoin hbr).cancel Z hw
    (hcut _ _ har) (hcut _ _ ht)⟩

theorem completed_of_matching_borels (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (ha : BorelSet a c w) (hb : BorelSet b c w) (hax : Sub a x) (hxb : Sub x b)
    (heq : ∃ r, Get mu a r ∧ Get mu b r) :
    Completed mu x c w ∧ ∃ e, DiffSet e b a ∧ NullBorel mu e c w := by
  obtain ⟨r,har,hbr⟩ := heq
  obtain ⟨e,he⟩ := Z.diff b a
  have hn := null_gap_of_matching Z hw hm ha hb (fun y hy => hxb y (hax y hy)) har hbr he
  refine ⟨⟨fun y hy => hb.1 y (hxb y hy),a,e,ha,hn,?_⟩,e,he,hn⟩
  intro y hne
  exact ⟨fun hy => Classical.byContradiction fun h => hne ((he y).mpr ⟨hxb y hy,h⟩),hax y⟩

theorem Smaller.target_injection (Z : ZF M) (hab : Smaller a b) (hg : MapTo g b c)
    (hgi : InjectiveOn g) : Smaller a c := by
  obtain ⟨f,hf,hfi,y,hy,hmiss⟩ := hab
  obtain ⟨k,hk,he⟩ := Z.makeMap a c (fun v => ∃ z,
    Get (v (par f)) (v fstV) z ∧ Get (v (par g)) z (v sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.Get) (by
      intro i hi
      obtain ⟨z,hz⟩ := hf.total hi
      obtain ⟨t,ht⟩ := hg.total (hf.range hz)
      refine ⟨t,⟨hg.range ht,z,hz,ht⟩,?_⟩
      rintro q ⟨_,v,hv,hq⟩
      have e := hf.single hv hz
      subst v
      exact hg.single hq ht)
  change ∀ x t, Get k x t → ∃ z, Get f x z ∧ Get g z t at he
  obtain ⟨l,hl⟩ := hg.total hy
  refine ⟨k,hk,?_,l,hg.range hl,?_⟩
  · intro i j t hi hj
    obtain ⟨z,hz,ht⟩ := he _ _ hi
    obtain ⟨v,hv,ht'⟩ := he _ _ hj
    have e := hgi _ _ _ ht' ht
    subst v
    exact hfi _ _ _ hz hv
  · intro i hi
    obtain ⟨v,hv,hl'⟩ := he _ _ hi
    exact hmiss i (hgi _ _ _ hl' hl ▸ hv)

/-- Project away the tags in the internal sum m + 0, only on the
target product of the strict comparison. -/
theorem RatLess.trim_zero (Z : ZF M) (hlt : RatLess i j h d) (hsum : SumNat h m n)
    (hn : EmptySet n) : RatLess i j m d := by
  obtain ⟨l,k,hl,hk,hsm⟩ := hlt
  obtain ⟨z,o,u,p,q,s,f,hz,ho,_,hp,hq,hs,hf,hfi,_⟩ := hsum
  obtain ⟨v,hv⟩ := Z.product m j
  have hread (x : M) (hx : x ∈ₘ h) : ∃ a y, Get f x a ∧ y ∈ₘ m ∧ OP a z y := by
    obtain ⟨a,ha⟩ := hf.total hx
    rcases (hs a).mp (hf.range ha) with h | h
    · obtain ⟨b,y,hb,hy,he⟩ := (hp a).mp h
      have eq := (One.single (o := o) ⟨z,hz,ho⟩ hz Z b).mp hb
      subst b
      exact ⟨a,y,ha,hy,he⟩
    · obtain ⟨_,y,_,hy,_⟩ := (hq a).mp h
      exact (hn _ hy).elim
  obtain ⟨g,hg,he⟩ := Z.makeMap k v (fun e => ∃ x y a b,
    OP (e fstV) x y ∧ Get (e (par f)) x a ∧ OP a (e (par z)) b ∧ OP (e sndV) b y)
    (by apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.OP
        apply D.conj; apply D.Get; apply D.conj; apply D.OP; apply D.OP)
    (by
      intro r hr
      obtain ⟨x,y,hx,hy,hr'⟩ := (hk r).mp hr
      obtain ⟨a,b,ha,hb,ha'⟩ := hread x hx
      obtain ⟨t,ht⟩ := Z.op b y
      refine ⟨t,⟨hv.get hb hy ht,x,y,a,b,hr',ha,ha',ht⟩,?_⟩
      rintro t' ⟨_,x',y',a',b',hx',ha'',hb',ht'⟩
      change OP r x' y' at hx'
      obtain ⟨ex,ey⟩ := hx'.inj hr'
      subst x' y'
      have ea := hf.single ha'' ha
      subst a'
      have eb := (hb'.inj ha').2
      subst b'
      exact Z.uniqOp ht' ht)
  change ∀ r t, Get g r t → ∃ x y a b,
    OP r x y ∧ Get f x a ∧ OP a z b ∧ OP t b y at he
  refine ⟨l,v,hl,hv,hsm.target_injection Z hg ?_⟩
  intro r r' t hr hr'
  obtain ⟨x,y,a,b,hr,ha,hb,ht⟩ := he _ _ hr
  obtain ⟨x',y',a',b',hr',ha',hb',ht'⟩ := he _ _ hr'
  obtain ⟨eb,ey⟩ := ht'.inj ht
  subst b' y'
  have ea := Z.uniqOp hb' hb
  subst a'
  have ex := hfi _ _ _ ha' ha
  subst x'
  exact Z.uniqOp hr hr'

theorem AddCuts.null_right_le (Z : ZF M) (hr : UnitCut r w) (ha : UnitCut a w)
    (hb : EmptySet b) (hadd : AddCuts r a b w) : Sub r a := by
  intro p hpr
  obtain ⟨i,j,hcode,_,hp⟩ := hr.1 p hpr
  obtain ⟨d,m,n,h,_,_,_,hm,hn,hsum,hlt⟩ := (hadd i j hcode).mp ⟨p,hp,hpr⟩
  have hzero : EmptySet n := by
    rcases hn with hn | ⟨q,_,hq⟩
    · exact hn
    · exact (hb _ hq).elim
  have hlt' := hlt.trim_zero Z hsum hzero
  rcases hm with hm | hm
  · obtain ⟨y,hy⟩ := hlt'.positive
    exact (hm _ hy).elim
  · obtain ⟨q,hq,hqa⟩ := ha.2.1 _ _ _ _ hcode hm hlt'
    exact Z.uniqOp hq hp ▸ hqa

theorem matching_of_null_gap (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (ha : BorelSet a c w) (hb : BorelSet b c w) (hab : Sub a b)
    (he : DiffSet e b a) (hn : NullBorel mu e c w) : ∃ r, Get mu a r ∧ Get mu b r := by
  have hprob := hm
  obtain ⟨s,hs,hmap,hcut,_,_,hadd,_⟩ := hprob
  obtain ⟨_,v,hv,hvz⟩ := hn
  obtain ⟨r,hr⟩ := hmap.2.1 _ ((hs _).mpr ha)
  obtain ⟨t,ht⟩ := hmap.2.1 _ ((hs _).mpr hb)
  obtain ⟨hd,hj⟩ := he.pieces hab
  have htr := (hadd _ _ _ _ _ _ hr hv hd hj ht).null_right_le Z (hcut _ _ ht) (hcut _ _ hr) hvz
  have eq : r = t := by
    apply Z.ext
    intro p
    refine ⟨fun hp => ?_,htr p⟩
    obtain ⟨i,j,_,_,hop⟩ := (hcut _ _ hr).1 p hp
    obtain ⟨t',ht',q,hq,hqt⟩ := Probability.mono Z hw hm ha hb hab
      (i := i) (j := j) ⟨r,hr,p,hop,hp⟩
    have et := hmap.2.2 _ _ _ ht' ht
    subst t'
    exact Z.uniqOp hq hop ▸ hqt
  exact ⟨t,eq ▸ hr,ht⟩

theorem completed_iff_matching_borels (Z : ZF M) (hw : Omega w) (hm : Probability mu c w) :
    Completed mu x c w ↔ ∃ a b r, BorelSet a c w ∧ BorelSet b c w ∧
      Sub a x ∧ Sub x b ∧ Get mu a r ∧ Get mu b r := by
  constructor
  · rintro ⟨_,b,e,hb,hn,hout⟩
    obtain ⟨l,hl⟩ := Z.diff b e
    obtain ⟨u,hu⟩ := Z.join b e
    have hbl := hb.relative_diff Z hn.1 hl
    have hbu := BorelSet.join hu hb hn.1
    have hlx : Sub l x := fun y h => (hout y ((hl y).mp h).2).mpr ((hl y).mp h).1
    have hxu : Sub x u := by
      intro y h
      by_cases hy : y ∈ₘ e
      · exact (hu y).mpr (.inr hy)
      · exact (hu y).mpr (.inl ((hout y hy).mp h))
    have hd : DiffSet e u l := by
      intro y
      rw [hu y,hl y]
      constructor
      · exact fun h => ⟨.inr h,fun k => k.2 h⟩
      · rintro ⟨h|h,k⟩
        · exact Classical.byContradiction fun hy => k ⟨h,hy⟩
        · exact h
    obtain ⟨r,hr,hr'⟩ := matching_of_null_gap Z hw hm hbl hbu
      (fun y h => hxu y (hlx y h)) hd hn
    exact ⟨l,u,r,hbl,hbu,hlx,hxu,hr,hr'⟩
  · rintro ⟨a,b,r,ha,hb,hax,hxb,har,hbr⟩
    exact (completed_of_matching_borels Z hw hm ha hb hax hxb ⟨r,har,hbr⟩).1

#check null_gap_of_matching
#check completed_of_matching_borels
#check matching_of_null_gap
#check completed_iff_matching_borels
#print axioms BorelSet.relative_diff
#print axioms DiffSet.pieces
#print axioms null_gap_of_matching
#print axioms completed_of_matching_borels
#print axioms Smaller.target_injection
#print axioms RatLess.trim_zero
#print axioms AddCuts.null_right_le
#print axioms matching_of_null_gap
#print axioms completed_iff_matching_borels
end IU.SmallTests
