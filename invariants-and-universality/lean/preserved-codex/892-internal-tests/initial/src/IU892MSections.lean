import IU892MBorel

/-! Internal vertical sections of arbitrary Borel relations. An entire
ordered sequence of sections is produced by a single formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {a b c d f h t w x y p : M}

theorem ZF.sectionOf (Z : ZF M) (d t c : M) : ∃ b, Section b d t c :=
  Z.cut c (fun e => Get (e (param d)) (e (param t)) (e arg)) (by apply D.Get)

theorem ZF.sections (Z : ZF M) (hf : Graph f w) (t c : M) :
    ∃ g, Graph g w ∧ ∀ i d b, Get f i d → Get g i b → Section b d t c := by
  obtain ⟨v,hv⟩ := Z.power c
  let R : Env2 M → Prop := fun e => ∃ d, Get (e (par f)) (e fstV) d ∧
    Section (e sndV) d (e (par t)) (e (par c))
  have dR : D R := by
    unfold R; apply D.ex; apply D.conj; apply D.Get; apply D.Section
  obtain ⟨g,hg,he⟩ := Z.makeMap w v R dR (by
    intro i hi
    obtain ⟨d,hd⟩ := hf.2.1 i hi
    obtain ⟨b,hb⟩ := Z.sectionOf d t c
    refine ⟨b,⟨(hv b).mpr (fun _ h => ((hb _).mp h).1),d,hd,hb⟩,?_⟩
    rintro u ⟨_,d',hd',hu⟩
    have e : d' = d := hf.2.2 _ _ _ hd' hd
    subst d'
    exact Z.ext fun x => (hu x).trans (hb x).symm)
  refine ⟨g,hg.1,fun i d b hd hb => ?_⟩
  obtain ⟨d',hd',e⟩ := he _ _ hb
  have eq : d' = d := hf.2.2 _ _ _ hd' hd
  subst d'
  exact e

theorem OP.read (Z : ZF M) (hop : OP p t x) (a : M) :
    Get a t x ↔ p ∈ₘ a := by
  constructor
  · rintro ⟨r,hr,h⟩
    exact Z.uniqOp hr hop ▸ h
  · exact fun h => ⟨p,hop,h⟩

theorem ProductOf.read (Z : ZF M) (h : ProductOf d a b) :
    Get d t x ↔ t ∈ₘ a ∧ x ∈ₘ b := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨i,j,hi,hj,he⟩ := (h p).mp hm
    obtain ⟨rfl,rfl⟩ := hp.inj he
    exact ⟨hi,hj⟩
  · rintro ⟨hi,hj⟩
    obtain ⟨p,hp⟩ := Z.op t x
    exact ⟨p,hp,h.get hi hj hp⟩

theorem section_borel (Z : ZF M) (hd : BorelRelation d c w) (ht : t ∈ₘ c)
    (hb : Section b d t c) : BorelSet b c w := by
  obtain ⟨h,hh,_,hB⟩ := hd
  obtain ⟨v,hv⟩ := Z.power h
  obtain ⟨s,hs⟩ := Z.cut v (fun e => ∃ r, Section r (e arg) (e (param t)) (e (param c)) ∧
    BorelSet r (e (param c)) (e (param w))) (by
      apply D.ex; apply D.conj; apply D.Section; apply D.BorelSet)
  have H (a : M) : a ∈ₘ s ↔ Sub a h ∧ ∃ r, Section r a t c ∧ BorelSet r c w :=
    (hs a).trans (and_congr (hv a) Iff.rfl)
  have full : BorelSet c c w := ⟨fun _ e => e,fun _ he => he.1.2.1⟩
  have empty {e : M} (he : EmptySet e) : BorelSet e c w :=
    full.diff (fun x => iff_of_false (he x) (fun h => h.2 h.1))
  have sigma : SquareSigma s h c w := by
    refine ⟨⟨fun _ ha => ((H _).mp ha).1,?_,?_,?_,?_⟩,?_⟩
    · exact (H h).mpr ⟨fun _ e => e,c,fun x =>
        ⟨fun e => ⟨e,(hh.read Z).mpr ⟨ht,e⟩⟩,And.left⟩,full⟩
    · intro A D ha hd
      obtain ⟨_,r,hr,hrb⟩ := (H A).mp ha
      obtain ⟨u,hu⟩ := Z.diff c r
      refine (H D).mpr ⟨fun _ e => ((hd _).mp e).1,u,?_,hrb.diff hu⟩
      intro x
      obtain ⟨p,hp⟩ := Z.op t x
      rw [hu x,hr x,hp.read Z D,hd p,← hp.read Z A,← hp.read Z h,hh.read Z]
      exact ⟨fun e => ⟨e.1,⟨ht,e.1⟩,fun m => e.2 ⟨e.1,m⟩⟩,
        fun e => ⟨e.1,fun m => e.2.2 m.2⟩⟩
    · intro A B D ha hb' hd
      obtain ⟨ha',r,hr,hrb⟩ := (H A).mp ha
      obtain ⟨hb'',q,hq,hqb⟩ := (H B).mp hb'
      obtain ⟨u,hu⟩ := Z.join r q
      refine (H D).mpr ⟨fun x e => ((hd x).mp e).elim (ha' x) (hb'' x),
        u,?_,BorelSet.join hu hrb hqb⟩
      intro x
      obtain ⟨p,hp⟩ := Z.op t x
      rw [hu x,hr x,hq x,hp.read Z D,hd p,← hp.read Z A,← hp.read Z B,and_or_left]
    · intro F D hf hu
      obtain ⟨g,hg,he⟩ := Z.sections hf.1 t c
      obtain ⟨u,hu'⟩ := Z.collect hg
      refine (H D).mpr ⟨?_,u,?_,BorelSet.seq hu' hg ?_⟩
      · intro p e
        obtain ⟨i,q,_,hq,hm⟩ := (hu p).mp e
        exact ((H q).mp (hf.range hq)).1 _ hm
      · intro x
        obtain ⟨p,hp⟩ := Z.op t x
        rw [hu' x,hp.read Z D,hu p]
        constructor
        · rintro ⟨i,q,hi,hq,hm⟩
          obtain ⟨A,ha⟩ := hf.total hi
          obtain ⟨hx,h⟩ := (he i A q ha hq x).mp hm
          exact ⟨hx,i,A,hi,ha,(hp.read Z A).mp h⟩
        · rintro ⟨hx,i,A,hi,ha,hm⟩
          obtain ⟨q,hq⟩ := hg.2.1 i hi
          exact ⟨i,q,hi,hq,(he i A q ha hq x).mpr ⟨hx,(hp.read Z A).mpr hm⟩⟩
      · intro i r hr
        obtain ⟨A,ha⟩ := hf.total (hg.domain hr)
        obtain ⟨_,q,hq,hqb⟩ := (H A).mp (hf.range ha)
        have e : q = r := Z.ext fun x => (hq x).trans (he i A r ha hr x).symm
        exact e ▸ hqb
    · intro A B D i j _ hj ha hb' hd
      apply (H D).mpr
      constructor
      · intro p e
        obtain ⟨x,y,hx,hy,hxy⟩ := (hd p).mp e
        exact hh.get ((ha x).mp hx).1 ((hb' y).mp hy).1 hxy
      · by_cases hta : t ∈ₘ A
        · have hbc : Sub B c := fun x e => ((hb' x).mp e).1
          refine ⟨B,fun x => ?_,hbc,fun s' hs' => hs'.2 B j hj hb'⟩
          exact ⟨fun hx => ⟨hbc _ hx,(hd.read Z).mpr ⟨hta,hx⟩⟩,
            fun hx => ((hd.read Z).mp hx.2).2⟩
        · obtain ⟨z,hz⟩ := Z.empty
          exact ⟨z,fun x => iff_of_false (hz _) (fun h => hta ((hd.read Z).mp h.2).1),empty hz⟩
  obtain ⟨_,r,hr,hrb⟩ := (H d).mp (hB s sigma)
  have e : r = b := Z.ext fun x => (hr x).trans (hb x).symm
  exact e ▸ hrb

#check ZF.sections
#check section_borel
#print axioms ZF.sections
#print axioms section_borel
end IU.SmallTests
