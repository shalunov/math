import S4104Conditional
import IU4102GeometryTransport
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P X O R p F b D j m i t Y U A z o : V}

/-- A list on the *actual raw classes*. Its i-th output on the raw
class of x is the entire K_i-class of the corresponding tower element. -/
structure Readers (X R Q a θ K p D b F : V) : Prop where
  carrier : ∀ x, x ∈ D ↔ row Q a x
  ident : ModelBijection (cls (el X) (meet R a)) (el D) b
  commutes : ∀ x A v, x ∈ X → rawClass X R a x A → (val b A v ↔ val p x v)
  list : MapList X R a θ F
  entry : ∀ i f, val F i f ↔ i ∈ θ ∧ Reader D K b i f

theorem readersExist (H : ZF V) (G : PrefixGeometry Q a P)
    (pr : Presentation w X O R a Q P p) (dom : internal (row Q a)) (θ K : V) :
    ∃ D b F, Readers X R Q a θ K p D b F := by
  obtain ⟨D,hD⟩ := dom
  obtain ⟨d,gd,sd,kd,ed⟩ := diagramClasses H G pr
  obtain ⟨b,gb,injB,ontoB,eb⟩ := quotientIdentification H G pr hD gd sd kd
  obtain ⟨F,gF,eF⟩ := readFamily (θ:=θ) (K:=K) H gb
  refine ⟨D,b,F,hD,⟨gb,injB,ontoB⟩,?_,⟨gF,fun i f fi =>
    readerGraph H gb ((eF i f).mp fi).2⟩,eF⟩
  intro x A v hx rx
  obtain ⟨T,xt⟩ := total gd hx
  have xa : val d x A := (ext H fun y => (ed x T xt y).trans (rx y).symm) ▸ xt
  rw [eb]
  refine ⟨?_,fun xv => ⟨x,xa,xv⟩⟩
  rintro ⟨y,ya,yv⟩
  obtain ⟨u,xu⟩ := total pr.quotient hx
  have e := (topKernel G pr xu yv).mp ((kd x y hx (typed gd ya).1).mp ⟨A,xa,ya⟩)
  exact e ▸ xu

theorem Readers.range (r : Readers X R Q a θ K p D b F) :
    ModelBijection (cls (el X) (meet R a)) (row Q a) b := by
  have e : el D = row Q a := funext fun x => propext (r.carrier x)
  exact e ▸ r.ident

theorem Readers.nextClass (H : ZF V) (r : Readers X R Q a θ K p D b F)
    {f x A v T : V} (hi : val F i f) (hx : x ∈ X)
    (rx : rawClass X R a x A) (xv : val p x v) :
    val f A T ↔ ∀ y, y ∈ T ↔ row Q a y ∧ rel K i v y := by
  have av := (r.commutes x A v hx rx).mpr xv
  rw [readerValue H ((r.entry i f).mp hi).2]
  constructor
  · rintro ⟨u,au,d⟩ y
    obtain rfl := unique r.ident.graph au av
    exact (d y).trans (and_congr_left fun _ => r.carrier y)
  intro h
  exact ⟨v,av,fun y => (h y).trans (and_congr_left fun _ => (r.carrier y).symm)⟩

theorem Readers.accurate (H : ZF V) (r : Readers X R Q a θ K p D b F)
    (obs : Observations Q a θ K) {f A B x y : V}
    (hi : val F i f) (ax : val b A x) (by' : val b B y) :
    kernel f A B ↔ rel K i x y := by
  have l := (r.entry i f).mp hi
  obtain ⟨_,rf,sy,tr⟩ := obs.2 i l.1
  exact readerKernel H r.ident.graph l.2 ax by'
    (fun u hu => rf u ((r.carrier u).mp hu)) sy tr

/-- One internal relation family on raw classes recovers every given
relation under b, without choosing any preimage representative. -/
def OnClasses (θ K b T : V) :=
  fam T (el θ) ∧ ∀ i A B, rel T i A B ↔ i ∈ θ ∧
    ∃ u v, val b A u ∧ val b B v ∧ rel K i u v

theorem Readers.lift (H : ZF V) (r : Readers X R Q a θ K p D b F) :
    ∃ T, OnClasses θ K b T :=
  actualPrefixPullback H r.ident.graph (graphDomain H r.ident.graph)

theorem Readers.prefix (r : Readers X R Q a θ K p D b F) {T A B x y : V}
    (lifted : OnClasses θ K b T) (ot : ord θ) (l : le i θ)
    (ax : val b A x) (by' : val b B y) :
    meet T i A B ↔ meet K i x y :=
  pulledPrefixMeet (subOfLe ot l) r.ident.graph lifted.2 ax by'

theorem Readers.imageClass (H : ZF V) (r : Readers X R Q a θ K p D b F)
    {T : V} (lifted : OnClasses θ K b T) (ot : ord θ) (l : le i θ)
    (c : cls (cls (el X) (meet R a)) (meet T i) A) :
    ∃ B g, cls (row Q a) (meet K i) B ∧ ModelBijection (el A) (el B) g ∧
      ∀ x y, val g x y ↔ x ∈ A ∧ val b x y :=
  actualImageClass H ⟨D,r.carrier⟩ r.range (fun _ _ _ _ => r.prefix lifted ot l) c

end IU4104.Successive
