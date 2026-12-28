import ValueBounds1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {P : InternalForcing M} {G : Set P.Conditions} (B : Ground M l) (g : Generic P G)
  {w : Nat → ZFSet.{u}} {T x y : ZFSet.{u}}

/- Collection on all pairs of subnames and conditions. No parameter refers to the filter. -/
include B in
theorem forced_witnesses (c : GroundCollection M) (m : T ∈ M) (hw : Names P w)
    (a : Sentence) :
    ∃ A ∈ M, (∀ y ∈ A, HereditaryName P y) ∧ ∀ x ∈ T, ∀ p : P.Conditions,
      (∃ y ∈ M, HereditaryName P y ∧ Force P p (push y (push x w)) a) →
        ∃ y ∈ A, Force P p (push y (push x w)) a := by
  let f := fun z : ZFSet.{u} × ZFSet.{u} => ∃ x ∈ M, ∃ p ∈ M,
    z.2 = pair x p ∧ Cert M P.carrier z.1 ∧
    Forces M P.carrier P.orderCode p (push z.1 (push x w)) a
  have d : Defin M (More (Param M)) f := by
    have cm := P.carrier_mem
    have om := P.order_mem
    unfold f
    apply existsGround
    apply existsGround
    apply Defin.conj
    · internal_def
    apply Defin.conj
    · apply Defin.cert <;> internal_def
    apply def_force a
    · internal_def
    · internal_def
    · exact .new
    rintro (_|(_|i))
    · exact More.old (More.old More.new)
    · exact More.old More.new
    · exact More.old (More.old (More.old (Param.const (hw i).1)))
  obtain ⟨Y,ym,q⟩ := c (B.space.prod m P.carrier_mem) d
  let A := ZFSet.sep (Cert M P.carrier) Y
  have am : A ∈ M := B.sep ym (.cert (.const P.carrier_mem) .arg)
  refine ⟨A,am,fun _ h => (certified P B.axioms (B.transitive am h)).mp (mem_sep.mp h).2,?_⟩
  rintro x i p ⟨y,ym,yn,h⟩
  obtain ⟨z,u,s,_,r,_,e,b,l⟩ := q _ (pair_mem_prod.mpr ⟨i,p.property⟩)
    ⟨y,ym,x,B.transitive m i,_,B.transitive P.carrier_mem p.property,rfl,
      (certified P B.axioms ym).mpr yn,h⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨z,mem_sep.mpr ⟨u,b⟩,l⟩

include B g in
theorem witness_truth (hw : Names P w) (a : Sentence) (xm : x ∈ M) (xn : HereditaryName P x)
    (ym : y ∈ M) (yn : HereditaryName P y) :
    Holds (extension P G) (push (val P G y) (push (val P G x) (fun i => val P G (w i)))) a ↔
      ∃ p ∈ G, Force P p (push y (push x w)) a := by
  have e : push (val P G y) (push (val P G x) (fun i => val P G (w i))) =
      fun i => val P G (push y (push x w) i) := by
    funext i
    rcases i with _|(_|i) <;> rfl
  rw [e]
  exact forcing_truth B.axioms g a ((hw.more xm xn).more ym yn)

include B g in
theorem ordinary_collection (c : GroundCollection M) : ModelCollection (extension P G) := by
  intro X m v hv a
  choose w wm wn e using fun i => (mem_extension P G _).mp (hv i)
  have n : Names P w := fun i => ⟨wm i,wn i⟩
  rw [funext e]
  obtain ⟨T,tm,tn,r,_⟩ := name_hull B m
  obtain ⟨A,am,an,h⟩ := forced_witnesses B c tm n a
  refine ⟨_,value_family_in B G am an,?_⟩
  rintro x i ⟨y,s,j⟩
  obtain ⟨t,u,rfl⟩ := r x i
  obtain ⟨z,k,l,rfl⟩ := (mem_extension P G y).mp s
  have t' {y} (ym : y ∈ M) (yn : HereditaryName P y) := witness_truth B g n a (B.transitive tm u) (tn _ u) ym yn
  obtain ⟨p,b,d⟩ := (t' k l).mp j
  obtain ⟨f,yf,ff⟩ := h t u p ⟨z,k,l,d⟩
  exact ⟨_,(value_family g).mpr ⟨f,yf,rfl⟩,(t' (B.transitive am yf) (an _ yf)).mpr ⟨p,b,ff⟩⟩

theorem GroundCollection.ordinary (c : GroundCollection M) : ModelCollection M := by
  intro X m v hv a
  exact c m (def_holds (v := fun z => push z.1 (push z.2 v)) a (by
    rintro (_|(_|i))
    · exact .new
    · exact More.old Param.arg
    · exact More.old (Param.const (hv i))))

end IU1634.Internal
