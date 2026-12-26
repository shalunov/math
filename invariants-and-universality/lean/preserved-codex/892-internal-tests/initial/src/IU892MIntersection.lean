import IU892MSimultaneous

/-! InvariantChoice 1448–1451. The two intersections with literal internal
Borel and null conclusions. No acceptance hypothesis is used to construct
the sets. The equivalences retain exactly the original ordered prefix
and one category exception at y, with the same t and u. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {P n t u h d c r b w f mu nu N a x : M}

theorem first_null (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (hf : FirstCosts f mu c w) (hN : MeetIn N c f w) : NullBorel mu N c w := by
  have hb := meet_borel Z hf.1 (fun i a e => (hf.2 i a e).1) hN
  apply null_of_budgets Z hw hm hb
  intro i hi hp o ho h
  obtain ⟨a,ha⟩ := hf.1.2.1 i hi
  obtain ⟨haB,hcost⟩ := hf.2 i a ha
  exact hcost hp o ho (hm.mono Z hw hb haB (fun x hx => ((hN x).mp hx).2 i a hi ha) h)

theorem second_null (Z : ZF M) (hw : Omega w) (hm : Probability nu c w)
    (hh : ProductOf h c c) (hf : SecondCosts f nu c w) (hN : MeetIn N h f w) :
    VerticalNull nu N c w := by
  have hb := meet_relation Z hh hf.1 (fun i a e => (hf.2 i a e).1) hN
  refine ⟨hb,fun r hr => ?_⟩
  obtain ⟨b,he⟩ := Z.sectionOf N r c
  have hB := section_borel Z hb hr he
  refine ⟨b,he,null_of_budgets Z hw hm hB ?_⟩
  intro i hi hp o ho hv
  obtain ⟨a,ha⟩ := hf.1.2.1 i hi
  obtain ⟨s,hs⟩ := Z.sectionOf a r c
  obtain ⟨haB,hcost⟩ := hf.2 i a ha
  apply hcost hp r s hr hs o ho
  refine hm.mono Z hw hB (section_borel Z haB hr hs) ?_ hv
  intro y hy
  obtain ⟨yc,p,hop,hm'⟩ := (he y).mp hy
  exact (hs y).mpr ⟨yc,p,hop,((hN p).mp hm').2 i a hi ha⟩

theorem HasBoth.range (ht : MapTo t d c) {y : M} (e : HasBoth t x y r) : r ∈ₘ c := by
  obtain ⟨_,_,he⟩ := e
  exact ht.range he

theorem first_intersection (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (_hh : PowerOf h n c) (_hd : ProductOf d h c) (ht : MapTo t d c)
    (hf : FirstCosts f mu c w) (P : M) :
    ∃ N, MeetIn N c f w ∧ NullBorel mu N c w ∧
      (CoversFirst P n t N c w ↔ AllFirst P n t f c w) := by
  obtain ⟨N,hN⟩ := Z.meet c f w
  have eq (x : M) (_hx : MapTo x n c) : FirstGood t x N c w ↔ EveryFirst t x f c w := by
    constructor
    · rintro ⟨b,hb,h⟩
      exact ⟨b,hb,fun y r hy he hn => ((hN r).mp (h y r hy he hn)).2⟩
    · rintro ⟨b,hb,h⟩
      exact ⟨b,hb,fun y r hy he hn => (hN r).mpr
        ⟨he.range ht,h y r hy he hn⟩⟩
  refine ⟨N,hN,first_null Z hw hm hf hN,?_⟩
  exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,fun x hx => (h x hx).trans (eq x hx)⟩,
    fun ⟨a,ha,h⟩ => ⟨a,ha,fun x hx => (h x hx).trans (eq x hx).symm⟩⟩

theorem second_intersection (Z : ZF M) (hw : Omega w) (hm : Probability nu c w)
    (_hh : PowerOf h n c) (_hd : ProductOf d h c) (ht : MapTo t d c) (hu : MapTo u h c)
    (hf : SecondCosts f nu c w) (P : M) :
    ∃ H N, ProductOf H c c ∧ MeetIn N H f w ∧ VerticalNull nu N c w ∧
      (CoversSecond P n t u N c w ↔ AllSecond P n t u f c w) := by
  obtain ⟨H,hH⟩ := Z.product c c
  obtain ⟨N,hN⟩ := Z.meet H f w
  have eq (x : M) (_hx : MapTo x n c) : SecondGood t u x N c w ↔ EverySecond t u x f c w := by
    constructor
    · rintro ⟨b,hb,h⟩
      refine ⟨b,hb,fun y r v hy he hv hn i a hi ha => ?_⟩
      obtain ⟨p,hp,hm'⟩ := h y r v hy he hv hn
      exact ⟨p,hp,((hN p).mp hm').2 i a hi ha⟩
    · rintro ⟨b,hb,h⟩
      refine ⟨b,hb,fun y r v hy he hv hn => ?_⟩
      obtain ⟨p,hp⟩ := Z.op r v
      exact ⟨p,hp,(hN p).mpr ⟨hH.get (he.range ht) (hu.range hv) hp,
        fun i a hi ha => (hp.read Z a).mp (h y r v hy he hv hn i a hi ha)⟩⟩
  refine ⟨H,N,hH,hN,second_null Z hw hm hH hf hN,?_⟩
  exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,fun x hx => (h x hx).trans (eq x hx)⟩,
    fun ⟨a,ha,h⟩ => ⟨a,ha,fun x hx => (h x hx).trans (eq x hx).symm⟩⟩

#check first_intersection
#check second_intersection
#print axioms first_intersection
#print axioms second_intersection
end IU.SmallTests
