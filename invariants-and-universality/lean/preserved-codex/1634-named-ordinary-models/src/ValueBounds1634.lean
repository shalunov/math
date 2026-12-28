import PrintedLMSW1634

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
  {X A T x y : ZFSet.{u}}

/-- Ordinary first-order Collection on membership formulas, with arbitrary parameters. -/
def ModelCollection (N : ZFSet.{u}) :=
  ∀ {X}, X ∈ N → ∀ {v}, Params N v → ∀ a : Sentence, ∃ Y ∈ N, ∀ x ∈ X,
    (∃ y ∈ N, Holds N (push y (push x v)) a) → ∃ y ∈ Y, Holds N (push y (push x v)) a

/-- The ground version, in the first-order syntax of GroundZF.sep. -/
def GroundCollection (M : ZFSet.{u}) :=
  ∀ {X}, X ∈ M → ∀ {f}, Defin M (More (Param M)) f → ∃ Y ∈ M, ∀ x ∈ X,
    (∃ y ∈ M, f (y,x)) → ∃ y ∈ Y, f (y,x)

def OrdinalChoice (N : ZFSet.{u}) :=
  ∀ {X}, X ∈ N → ∃ k ∈ N, OrdinalSet k ∧ Below N X k

/-- Transitive set model using the ordinary closure formulation.
    Extensionality and Foundation are inherited from the surrounding ZFSet. -/
structure TransitiveZFC (N : ZFSet.{u}) : Prop extends Space N where
  infinity : omega ∈ N
  unions : ∀ {X}, X ∈ N → sUnion X ∈ N
  collection : ModelCollection N
  choice : OrdinalChoice N

theorem value_family_name (h : ∀ x ∈ A, HereditaryName P x) :
    HereditaryName P (prod A P.carrier) := by
  rw [hereditaryName_iff]
  intro e he
  obtain ⟨x,hx,p,hp,rfl⟩ := mem_prod.mp he
  exact ⟨_,⟨p,hp⟩,rfl,h _ hx⟩

include g in
theorem value_family : y ∈ val P G (prod A P.carrier) ↔ ∃ x ∈ A, y = val P G x := by
  rw [mem_val]
  constructor
  · rintro ⟨x,p,h,_,e⟩
    exact ⟨x,(pair_mem_prod.mp h).1,e⟩
  rintro ⟨x,h,rfl⟩
  obtain ⟨p,hp⟩ := g.nonempty
  exact ⟨x,p,pair_mem_prod.mpr ⟨h,p.property⟩,hp,rfl⟩

include B in
theorem value_family_in (G : Set P.Conditions) (m : A ∈ M)
    (h : ∀ x ∈ A, HereditaryName P x) :
    val P G (prod A P.carrier) ∈ extension P G :=
  (mem_extension P G _).mpr ⟨_,B.space.prod m P.carrier_mem,value_family_name h,rfl⟩

include B in
theorem name_hull (m : X ∈ extension P G) :
    ∃ A ∈ M, (∀ x ∈ A, HereditaryName P x) ∧
      (∀ y ∈ X, ∃ x ∈ A, y = val P G x) ∧
      ∀ y ∈ sUnion X, ∃ x ∈ A, y = val P G x := by
  obtain ⟨s,sm,sn,rfl⟩ := (mem_extension P G X).mp m
  obtain ⟨T,tm,ts,tr⟩ := transitiveCover P (B.axioms.basic.checkFragment P) sm
  let A := ZFSet.sep (Cert M P.carrier) T
  have am : A ∈ M := B.sep tm (.cert (.const P.carrier_mem) .arg)
  have an : ∀ x ∈ A, HereditaryName P x :=
    fun _ h => (certified P B.axioms (B.transitive am h)).mp (mem_sep.mp h).2
  have step {x y} (h : x ∈ A) (k : y ∈ val P G x) : ∃ z ∈ A, y = val P G z := by
    obtain ⟨z,p,hp,_,rfl⟩ := (mem_val P G _ _).mp k
    have u := tr _ (tr _ (tr _ (mem_sep.mp h).1 _ hp) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)
    exact ⟨_,mem_sep.mpr ⟨u,(certified P B.axioms (B.transitive tm u)).mpr
      (hereditary_child P (an _ h) hp)⟩,rfl⟩
  have sv : s ∈ A := mem_sep.mpr ⟨ts,(certified P B.axioms sm).mpr sn⟩
  refine ⟨A,am,an,fun _ h => step sv h,?_⟩
  intro y h
  obtain ⟨z,hz,k⟩ := mem_sUnion.mp h
  obtain ⟨w,u,rfl⟩ := step sv hz
  exact step u k

include B g in
theorem ordinary_unions (m : X ∈ extension P G) : sUnion X ∈ extension P G := by
  obtain ⟨A,am,an,_,s⟩ := name_hull B m
  have U := generic_space B.axioms g
  have v := two m m
  have h : ZFSet.sep (fun y => ∃ x ∈ X, y ∈ x) (val P G (prod A P.carrier)) ∈ extension P G :=
    coded U (value_family_in B G am an) v (by space_def U v; exact input.up)
  have e : sUnion X = ZFSet.sep (fun y => ∃ x ∈ X, y ∈ x) (val P G (prod A P.carrier)) :=
    ZFSet.ext fun y => (Iff.intro
      (fun i => ⟨(value_family g).mpr (s _ i),mem_sUnion.mp i⟩)
      (fun i => mem_sUnion.mpr i.2)).trans mem_sep.symm
  rwa [e]

end IU1634.Internal
