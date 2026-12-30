import SharpActualEMSupported
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop} {y j i U n m s t a b k : V.obj}

/-- Names actually read among the later fixed entries. Repeated reads are
counted only once. Neither m nor n is assumed externally standard. -/
def sharpEMObserved (V : ZFCModel.{0}) (m n s t k a b : V.obj) : Set V.obj :=
  {v | ∃ h l, V.mem h m ∧ V.mem l n ∧ V.mem k l ∧
    V.app a h = V.app s l ∧ V.app b h = V.app t l ∧ v = V.app s l}

/-- External finiteness is used for this ordering argument only.
The order is inherited from actual ordinal membership below the cap. -/
theorem sharp_actual_em_order_support {Y : Set V.obj} (oj : V.Ordinal j)
    (finite : Y.Finite) (pos : ∀ v, v ∈ Y → J v ∧ V.mem y v ∧ V.mem v j) :
    ∃ m, ∃ z : Fin m → V.obj, sharpEMSupport V J y j z ∧ ∀ v, v ∈ Y → ∃ l, v = z l := by
  classical
  let r (x v : Y) := V.mem x.val v.val
  have ord (v : Y) := ord_mem oj (pos _ v.property).2.2
  let : IsStrictTotalOrder Y r := {
    irrefl := fun v => IU16410.not_self V v.val
    trans := fun x v z xv vz => (ord z).1 _ vz _ xv
    trichotomous := by
      intro x v a b
      rcases sharp_actual_em_receiver_compare (ord x) (ord v) with eq|xv|vx
      · exact Subtype.ext eq
      · exact (a xv).elim
      · exact (b vx).elim }
  let : LinearOrder Y := linearOrderOfSTO r
  let : Fintype Y := finite.fintype
  let e : Fin (Fintype.card Y) ≃o Y := Fintype.orderIsoFinOfCardEq Y rfl
  refine ⟨_,fun l => (e l).val,⟨fun l => pos _ (e l).property,fun l k lt => e.strictMono lt⟩,?_⟩
  intro v vy
  exact ⟨e.symm ⟨v,vy⟩,congrArg Subtype.val (e.apply_symm_apply ⟨v,vy⟩).symm⟩

theorem sharp_actual_em_observed_support {P : V.obj → Prop} (oj : V.Ordinal j)
    (ls : sharpEMFrameLater V U (fun x => P x ∧ V.mem x j) i n s) (kn : V.mem k n)
    (finite : (sharpEMObserved V m n s t k a b).Finite)
    (inside : ∀ v, v ∈ sharpEMObserved V m n s t k a b → J v) :
    ∃ r, ∃ z : Fin r → V.obj, sharpEMSupport V J (V.app s k) j z ∧
      ∀ v, v ∈ sharpEMObserved V m n s t k a b → ∃ l, v = z l := by
  apply sharp_actual_em_order_support oj finite
  intro v hv
  have jv := inside v hv
  obtain ⟨_,l,_,ln,kl,_,_,rfl⟩ := hv
  exact ⟨jv,ls.2.2 _ _ kn ln kl,(ls.2.1 _ ln).1.2⟩

theorem sharp_actual_em_observed_mono {d : V.obj} (sub : V.sub m d) :
    sharpEMObserved V m n s t k a b ⊆ sharpEMObserved V d n s t k a b := by
  rintro v ⟨h,l,hm,ln,kl,p⟩
  exact ⟨h,l,sub _ hm,ln,kl,p⟩

/-- Infinitely many distinct observed names require both a nonstandard
reading prefix and a nonstandard supply of later tuple entries. -/
theorem sharp_actual_em_infinite_observations
    (inf : (sharpEMObserved V m n s t k a b).Infinite) :
    {h | V.mem h m}.Infinite ∧ {l | V.mem l n ∧ V.mem k l}.Infinite := by
  constructor
  · intro finite
    apply inf
    apply (finite.image (V.app a)).subset
    rintro v ⟨h,_,hm,_,_,e,_,rfl⟩
    exact ⟨h,hm,e⟩
  intro finite
  apply inf
  apply (finite.image (V.app s)).subset
  rintro v ⟨_,l,_,ln,kl,_,_,rfl⟩
  exact ⟨l,⟨ln,kl⟩,rfl⟩
end IU13B2.Dyadic.InternalTree.Loom
