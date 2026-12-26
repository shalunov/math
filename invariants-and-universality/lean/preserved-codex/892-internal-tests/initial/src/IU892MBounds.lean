import IU892MSections

/-! The exact cut comparison for budgets tending to zero, in the model's
own arithmetic. No assumption that a nonstandard positive real exceeds a
positive standard rational. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {z o m n i j k d a b c w mu r : M}

theorem One.single (ho : One o) (hz : EmptySet z) (Z : ZF M) : Singleton o z := by
  obtain ⟨u,hu,h⟩ := ho
  have e := Z.uniqEmpty hu hz
  subst u
  exact fun x => (h x).trans ⟨fun t => t.elim (fun g => (hz x g).elim) id,Or.inr⟩

theorem ZF.one (Z : ZF M) (hw : Omega w) : ∃ o, One o ∧ o ∈ₘ w := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨o,ho⟩ := Z.succ z
  exact ⟨o,⟨z,hz,ho⟩,hw.1.2 _ _ hzw ho⟩

theorem ZF.sumZero (Z : ZF M) (m : M) (hz : EmptySet z) : SumNat m m z := by
  obtain ⟨o,ho⟩ := Z.succ z
  have hsingle := One.single (o := o) ⟨z,hz,ho⟩ hz Z
  obtain ⟨t,ht⟩ := Z.sing o
  obtain ⟨a,ha⟩ := Z.product o m
  obtain ⟨b,hb⟩ := Z.product t z
  obtain ⟨s,hs⟩ := Z.join a b
  have src (q : M) (hq : q ∈ₘ s) : ∃ i, i ∈ₘ m ∧ OP q z i := by
    rcases (hs q).mp hq with h | h
    · obtain ⟨u,i,hu,hi,he⟩ := (ha q).mp h
      have e := (hsingle u).mp hu
      subst u
      exact ⟨i,hi,he⟩
    · obtain ⟨_,v,_,hv,_⟩ := (hb q).mp h
      exact (hz v hv).elim
  obtain ⟨f,hf,he⟩ := Z.makeMap m s (fun e => OP (e sndV) (e (par z)) (e fstV))
    (by apply D.OP) (by
      intro i hi
      obtain ⟨p,hp⟩ := Z.op z i
      exact ⟨p,⟨(hs p).mpr (.inl (ha.get ((hsingle z).mpr rfl) hi hp)),hp⟩,
        fun _ h => Z.uniqOp h.2 hp⟩)
  change ∀ i p, Get f i p → OP p z i at he
  refine ⟨z,o,t,a,b,s,f,hz,ho,ht,ha,hb,hs,hf,
    fun i j p hi hj => ((he i p hi).inj (he j p hj)).2,?_⟩
  intro q hq
  obtain ⟨i,hi,hop⟩ := src q hq
  obtain ⟨p,hp⟩ := hf.total hi
  exact ⟨i,Z.uniqOp (he _ _ hp) hop ▸ hp⟩

theorem UnitCut.record (h : UnitCut r w) (g : Get r i j) : RatCode i j w ∧ i ∈ₘ j := by
  obtain ⟨p,hp,hm⟩ := g
  obtain ⟨a,b,hab,ha,he⟩ := h.1 p hm
  obtain ⟨rfl,rfl⟩ := hp.inj he
  exact ⟨hab,ha⟩

theorem RatLess.positive (h : RatLess i j n d) : Positive n := by
  obtain ⟨a,b,_,hb,_,_,_,y,hy,_⟩ := h
  obtain ⟨x,_,hx,_⟩ := (hb y).mp hy
  exact ⟨x,hx⟩

theorem rat_unit_lt (Z : ZF M) (ho : One o) (hk : Succ k d) (hn : Positive n) :
    RatLess o k n d := by
  obtain ⟨z,hz⟩ := Z.empty
  have hes := ho.single hz Z
  obtain ⟨u,hu⟩ := hn
  obtain ⟨a,ha⟩ := Z.product o d
  obtain ⟨b,hb⟩ := Z.product n k
  have src (p : M) (hp : p ∈ₘ a) : ∃ j, j ∈ₘ d ∧ OP p z j := by
    obtain ⟨x,j,hx,hj,h⟩ := (ha p).mp hp
    have e := (hes x).mp hx
    subst x
    exact ⟨j,hj,h⟩
  obtain ⟨f,hf,he⟩ := Z.makeMap a b (fun e => ∃ j, j ∈ₘ e (par d) ∧
    OP (e fstV) (e (par z)) j ∧ OP (e sndV) (e (par u)) j)
    (by apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.OP; apply D.OP)
    (by
      intro p hp
      obtain ⟨j,hj,hop⟩ := src p hp
      obtain ⟨q,hq⟩ := Z.op u j
      refine ⟨q,⟨hb.get hu ((hk j).mpr (.inl hj)) hq,j,hj,hop,hq⟩,?_⟩
      rintro t ⟨_,l,_,hl,ht⟩
      have e : j = l := (hop.inj hl).2
      subst l
      exact Z.uniqOp ht hq)
  change ∀ p q, Get f p q → ∃ j, j ∈ₘ d ∧ OP p z j ∧ OP q u j at he
  obtain ⟨q,hq⟩ := Z.op u d
  refine ⟨a,b,ha,hb,f,hf,?_,q,hb.get hu ((hk d).mpr (.inr rfl)) hq,?_⟩
  · intro p t v hp ht
    obtain ⟨j,_,hp',hv⟩ := he _ _ hp
    obtain ⟨l,_,ht',hv'⟩ := he _ _ ht
    have e := (hv.inj hv').2
    subst l
    exact Z.uniqOp hp' ht'
  · intro p hp
    obtain ⟨j,hj,_,ht⟩ := he _ _ hp
    have e := (ht.inj hq).2
    subst j
    exact Z.irrefl d hj

theorem Probability.mono (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (ha : BorelSet a c w) (hb : BorelSet b c w) (hab : Sub a b)
    (h : PositiveAt mu a i j) : PositiveAt mu b i j := by
  obtain ⟨s,hs,hmap,hcut,_,_,hadd,_⟩ := hm
  obtain ⟨v,hv⟩ := Z.diff c b
  obtain ⟨g,hg⟩ := Z.join v a
  obtain ⟨e,he⟩ := Z.diff c g
  have heb : BorelSet e c w := (BorelSet.join hg (hb.diff hv) ha).diff he
  have hd : DisjointIn a e := fun x hxa hxe => ((he x).mp hxe).2 ((hg x).mpr (.inr hxa))
  have hj : JoinSet b a e := by
    intro x
    constructor
    · intro hx
      by_cases hxa : x ∈ₘ a
      · exact .inl hxa
      · refine .inr ((he x).mpr ⟨hb.1 x hx,?_⟩)
        intro hxg
        exact ((hg x).mp hxg).elim (fun h' => ((hv x).mp h').2 hx) hxa
    · rintro (hx|hx)
      · exact hab x hx
      · by_contra hn
        obtain ⟨hc,hng⟩ := (he x).mp hx
        exact hng ((hg x).mpr (.inl ((hv x).mpr ⟨hc,hn⟩)))
  obtain ⟨r,hr,hrij⟩ := h
  obtain ⟨v',hv'⟩ := hmap.2.1 _ ((hs e).mpr heb)
  obtain ⟨t,ht⟩ := hmap.2.1 _ ((hs b).mpr hb)
  have hc := hcut _ _ hr
  obtain ⟨m,d,hm',hlt⟩ := hc.2.2 i j hrij
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  have hmcode := (hc.record hm').1
  exact ⟨t,ht,(hadd _ _ _ _ _ _ hr hv' hd hj ht i j (hc.record hrij).1).mpr
    ⟨d,m,z,m,hmcode,hzw,hmcode.1,.inr hm',.inl hz,Z.sumZero m hz,hlt⟩⟩

def Budget (mu a d : M) : Prop := ∀ o, One o → ¬ PositiveAt mu a o d

theorem null_of_budgets (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (ha : BorelSet a c w) (h : ∀ d, d ∈ₘ w → Positive d → Budget mu a d) : NullBorel mu a c w := by
  obtain ⟨s,hs,hmap,hcut,_⟩ := hm
  obtain ⟨r,hr⟩ := hmap.2.1 _ ((hs a).mpr ha)
  have hc := hcut a r hr
  refine ⟨ha,r,hr,fun p hp => ?_⟩
  obtain ⟨i,j,_,_,hop⟩ := hc.1 p hp
  obtain ⟨n,d,hn,hlt⟩ := hc.2.2 i j ⟨p,hop,hp⟩
  obtain ⟨k,hk⟩ := Z.succ d
  have hkw := hw.1.2 d k (hc.record hn).1.2.1 hk
  have hpos : Positive k := ⟨d,(hk d).mpr (.inr rfl)⟩
  obtain ⟨o,ho,how⟩ := Z.one hw
  exact h k hkw hpos o ho ⟨r,hr,hc.2.1 o k n d ⟨how,hkw,hpos⟩ hn
    (rat_unit_lt Z ho hk hlt.positive)⟩

#check Probability.mono
#check null_of_budgets
#print axioms Probability.mono
#print axioms null_of_budgets
end IU.SmallTests
