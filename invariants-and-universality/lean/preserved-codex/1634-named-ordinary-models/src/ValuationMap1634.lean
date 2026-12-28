import OrderedNames1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {G : Set P.Conditions} (g : Generic P G)
  {x y z A T : ZFSet.{u}}

def NamedValuationEntry (M C F x z : ZFSet.{u}) :=
  ∃ y ∈ M, pair x y ∈ F ∧ IsNamedPair M C x y z

include B in
theorem valuation_names (P : InternalForcing M) (c : GroundCollection M) (am : A ∈ M) :
    ∃ T ∈ M, ∀ z, z ∈ T ↔ ∃ x ∈ A, z = namePair P.carrier x (checkName P x) := by
  have base := B.axioms.basic.checkFragment P
  obtain ⟨F,fm,h⟩ := checkGraph P base am
  have k := CheckFormula.correct P base.toGroundBase h.1
  have u := (CheckFormula.entry P k (CheckFormula.canonical P base.toGroundBase h)).2.2
  have cm := P.carrier_mem
  have iff' {x z} (h : x ∈ A) (m : z ∈ M) :
      NamedValuationEntry M P.carrier F x z ↔ z = namePair P.carrier x (checkName P x) := by
    have xm := B.transitive am h
    constructor
    · rintro ⟨y,ym,e,q⟩
      rw [← (CheckFormula.entry P k e).1]
      exact (pair_name_correct B cm xm ym m).mp q
    intro j
    have ym := checkName_mem P base xm
    exact ⟨_,ym,u x h,(pair_name_correct B cm xm ym m).mpr j⟩
  have d : Defin M (More (Param M)) (fun w => NamedValuationEntry M P.carrier F w.2 w.1) := by
    unfold NamedValuationEntry IsNamedPair IsDouble
    internal_def
  obtain ⟨V,vm,b⟩ := c am d
  let cut := fun z => ∃ x ∈ M, x ∈ A ∧ NamedValuationEntry M P.carrier F x z
  have wm : ZFSet.sep cut V ∈ M := B.sep vm (by
    unfold cut NamedValuationEntry IsNamedPair IsDouble
    internal_def)
  refine ⟨_,wm,?_⟩
  intro z
  rw [mem_sep]
  constructor
  · rintro ⟨i,x,_,a,p⟩
    exact ⟨_,a,(iff' a (B.transitive vm i)).mp p⟩
  rintro ⟨x,a,rfl⟩
  have xm := B.transitive am a
  have zm := pair_name_in B cm xm (checkName_mem P base xm)
  have w := (iff' a zm).mpr rfl
  obtain ⟨t,tv,s⟩ := b _ a ⟨_,zm,w⟩
  exact ⟨(iff' a (B.transitive vm tv)).mp s ▸ tv,x,xm,a,w⟩

include B g in
theorem internal_valuation (c : GroundCollection M) (am : A ∈ M)
    (an : ∀ x ∈ A, HereditaryName P x) :
    ∃ V ∈ extension P G, ∀ y x, pair y x ∈ V ↔ x ∈ A ∧ y = val P G x := by
  obtain ⟨T,tm,e⟩ := valuation_names B P c am
  have tn : ∀ z ∈ T, HereditaryName P z := by
    intro z hz
    obtain ⟨x,i,rfl⟩ := (e z).mp hz
    exact pair_hered (an x i) (hereditary_checkName P x)
  refine ⟨_,value_family_in B G tm tn,?_⟩
  intro y x
  rw [value_family g]
  constructor
  · rintro ⟨z,u,j⟩
    obtain ⟨t,i,rfl⟩ := (e z).mp u
    rw [val_pair g,val_checkName P G g.nonempty] at j
    obtain ⟨j,rfl⟩ := pair_inj.mp j
    exact ⟨i,j⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,(e _).mpr ⟨_,i,rfl⟩,by rw [val_pair g,val_checkName P G g.nonempty]⟩

include B g in
theorem ordinary_choice (c : GroundCollection M) (o : OrdinalChoice M) :
    OrdinalChoice (extension P G) := by
  intro X m
  obtain ⟨A,am,an,f,_⟩ := name_hull B m
  obtain ⟨T,tm,e⟩ := internal_valuation B g c am an
  obtain ⟨k,km,d,F,fm,r⟩ := o am
  have inc : M ⊆ extension P G := fun _ a => stock_in_extension P g B.axioms.basic a
  refine ⟨_,inc km,d,least_index (generic_space B.axioms g) m (inc am) (inc km) d
    ⟨F,inc fm,r⟩ tm ?_ ?_⟩
  · intro y hy
    obtain ⟨x,u,q⟩ := f y hy
    exact ⟨_,u,(e y x).mpr ⟨u,q⟩⟩
  exact fun y z x a b => ((e y x).mp a).2.trans ((e z x).mp b).2.symm

end IU1634.Internal
