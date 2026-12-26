import IU4102ClassReaders
import IU4103Upper
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The manifest raw-class carrier for the genuine top-rank diagram
relation, formed without selecting any diagram to represent its class. -/
theorem diagramClassSet (H : ZF V) {X R a d : V}
    (gd : graph d (el X) (cls (el X) (meet R a)))
    (sd : onto d (cls (el X) (meet R a))) :
    internal (cls (el X) (meet R a)) := by
  obtain ⟨P,hP⟩ := H.2.2.2.2.2.1 X
  obtain ⟨C,hC⟩ := sep H P (fun A => ∃ x, val d x A) (ex (valF 2 0 1))
    (fun _ => d) (by intro; simp only [exS,valS,push])
  refine ⟨C,fun A => (hC A).trans ⟨fun ⟨_,_,h⟩ => (typed gd h).2,fun h => ?_⟩⟩
  obtain ⟨x,hx⟩ := sd A h
  obtain ⟨y,_,e⟩ := h
  exact ⟨(hP A).mpr (fun z hz => ((e z).mp hz).1),x,hx⟩

/-- The two quotient presentations give one internal bijection, not a choice
of representatives. The bijection works over the entire raw diagram space. -/
theorem quotientIdentification (H : ZF V) {w X B R a Q P p d D : V}
    (G : PrefixGeometry Q a P) (W : Presentation w X B R a Q P p)
    (hD : ∀ x, x ∈ D ↔ row Q a x)
    (gd : graph d (el X) (cls (el X) (meet R a)))
    (sd : onto d (cls (el X) (meet R a)))
    (kd : ∀ x y, x ∈ X → y ∈ X → (kernel d x y ↔ meet R a x y)) :
    ∃ q, graph q (cls (el X) (meet R a)) (el D) ∧ inj q ∧ onto q (el D) ∧
      ∀ A u, val q A u ↔ ∃ x, val d x A ∧ val p x u := by
  have eq (x y : V) (hx : x ∈ X) (hy : y ∈ X) : kernel d x y ↔ kernel p x y := by
    obtain ⟨u,hu⟩ := total W.quotient hx
    obtain ⟨v,hv⟩ := total W.quotient hy
    exact (kd x y hx hy).trans ((topKernel G W hu hv).trans (kerEq W.quotient hu hv).symm)
  obtain ⟨q,hq,k⟩ := descend H (diagramClassSet H gd sd) gd sd W.quotient
    (by rintro x y ⟨A,hx,hy⟩; exact (eq x y (typed gd hx).1 (typed gd hy).1).mp ⟨A,hx,hy⟩)
  have typeEq : row Q a = el D := funext fun x => propext (hD x).symm
  refine ⟨q,typeEq ▸ hq,?_,?_,k⟩
  · intro A C u s t
    obtain ⟨x,hx,hu⟩ := (k A u).mp s
    obtain ⟨y,hy,hv⟩ := (k C u).mp t
    exact (kerEq gd hx hy).mp ((eq x y (typed gd hx).1 (typed gd hy).1).mpr ⟨u,hu,hv⟩)
  · intro u hu
    obtain ⟨x,hx⟩ := W.surj u ((hD u).mp hu)
    obtain ⟨A,hA⟩ := total gd (typed W.quotient hx).1
    exact ⟨A,(k A u).mpr ⟨x,hA,hx⟩⟩

def CutPullback (Q a P θ K j m : V) : Prop :=
  graph j (el θ) (fun k => le k a) ∧
  graph m (row Q a) (row Q a) ∧ inj m ∧
  ∀ i k x y u v, val j i k → val m x u → val m y v →
    (rel K i u v ↔ meet P k x y)

/-- The quotient-level simultaneous pullback uses exactly the common Borel
self-reduction of the original diagram presentation. It applies to the entire
ordinal family of arbitrary equivalences, not only a countable subfamily. -/
theorem commonDescent (H : ZF V) {w X B R a Q P p θ S K : V}
    (G : PrefixGeometry Q a P) (W : Presentation w X B R a Q P p)
    (sim : Simultaneous w X B R a) (oθ : ord θ) (leg : legal Q a θ S K)
    (dom : internal (row Q a)) :
    ∃ j m, CutPullback Q a P θ K j m := by
  obtain ⟨D,hD⟩ := dom
  obtain ⟨d,gd,sd,kd,ed⟩ := diagramClasses H G W
  obtain ⟨q,gq,_,_,eq⟩ := quotientIdentification H G W hD gd sd kd
  obtain ⟨F,hF,eF⟩ := readFamily (θ := θ) (K := K) H gq
  have mapList : MapList X R a θ F :=
    ⟨hF,fun i f fi => readerGraph H gq ((eF i f).mp fi).2⟩
  obtain ⟨r,j,gr,_bor,gj,reduce,cuts⟩ := sim θ F oθ mapList
  obtain ⟨t,gt,et⟩ := chain H gr W.quotient
  have iffKer (x y : V) (hx : x ∈ X) (hy : y ∈ X) : kernel p x y ↔ kernel t x y := by
    obtain ⟨u,hu⟩ := total gr hx
    obtain ⟨v,hv⟩ := total gr hy
    obtain ⟨i,hi⟩ := total W.quotient (typed gr hu).2
    obtain ⟨k,hk⟩ := total W.quotient (typed gr hv).2
    obtain ⟨b,hb⟩ := total W.quotient hx
    obtain ⟨c,hc⟩ := total W.quotient hy
    exact (kerEq W.quotient hb hc).trans
      ((topKernel G W hb hc).symm.trans ((reduce x y u v hu hv).trans
        ((topKernel G W hi hk).trans
          (kerEq gt ((et x i).mpr ⟨u,hu,hi⟩) ((et y k).mpr ⟨v,hv,hk⟩)).symm)))
  obtain ⟨m,gm,em⟩ := descend H ⟨D,hD⟩ W.quotient W.surj gt (by
    rintro x y ⟨z,hx,hy⟩
    exact (iffKer x y (typed W.quotient hx).1 (typed W.quotient hy).1).mp ⟨z,hx,hy⟩)
  refine ⟨j,m,gj,gm,?_,?_⟩
  · intro x y z hx hy
    obtain ⟨s,ps,ts⟩ := (em x z).mp hx
    obtain ⟨t',pt,tt⟩ := (em y z).mp hy
    exact (kerEq W.quotient ps pt).mp
      ((iffKer s t' (typed W.quotient ps).1 (typed W.quotient pt).1).mpr ⟨z,ts,tt⟩)
  · intro i k x y u v ij xu yv
    obtain ⟨s,ps,ts⟩ := (em x u).mp xu
    obtain ⟨t',pt,tt⟩ := (em y v).mp yv
    obtain ⟨s',rs,pu⟩ := (et s u).mp ts
    obtain ⟨t'',rt,pv⟩ := (et t' v).mp tt
    obtain ⟨A,da⟩ := total gd (typed gr rs).2
    obtain ⟨C,dc⟩ := total gd (typed gr rt).2
    have iθ := (typed gj ij).1
    obtain ⟨f,hf⟩ := total hF iθ
    obtain ⟨_,krefl,ksymm,ktr⟩ := leg.2.1 i iθ
    have ker := readerKernel H gq ((eF i f).mp hf).2
      ((eq A u).mpr ⟨s',da,pu⟩) ((eq C v).mpr ⟨t'',dc,pv⟩)
      (fun z hz => krefl z ((hD z).mp hz)) ksymm ktr
    exact ker.symm.trans ((cuts i f k s t' s' t'' A C hf ij rs rt (ed s' A da) (ed t'' C dc)).trans
      (W.agree k (typed gj ij).2 s t' x y ps pt))

/-- A single quotient injection handles intersections for every internal S,
including the empty set, without an enumeration of S or choices of witnesses. -/
theorem pullbackMeet {Q a P θ K j m S u x y b c : V}
    (h : CutPullback Q a P θ K j m) (s : sub S θ) (uS : sup j S u)
    (xb : val m x b) (yc : val m y c) : meet K S b c ↔ meet P u x y := by
  constructor
  · intro hbc r hr
    obtain ⟨i,k,hi,ik,rk⟩ := (uS r).mp hr
    exact ((h.2.2.2 i k x y b c ik xb yc).mp (hbc i hi)) r rk
  · intro hxy i hi
    obtain ⟨k,ik⟩ := total h.1 (s i hi)
    exact (h.2.2.2 i k x y b c ik xb yc).mpr fun r rk =>
      hxy r ((uS r).mpr ⟨i,k,hi,ik,rk⟩)

end IU4102.Native
