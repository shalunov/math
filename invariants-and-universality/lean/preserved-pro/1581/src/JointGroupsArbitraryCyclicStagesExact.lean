import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.SetTheory.Cardinal.Arithmetic
import JointGroupsBoundedDecompositionExact
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.ToDFinsupp

set_option autoImplicit false

section

universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def eventuallyZero (A : Type u) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {f | ∃ N : ℕ, ∀ n ≥ N, f n = 0}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N,hN⟩ ⟨M,hM⟩
    exact ⟨max N M,fun n hn => by
      change f n + g n = 0
      rw [hN n ((le_max_left N M).trans hn),hM n ((le_max_right N M).trans hn),add_zero]⟩
  neg_mem' := by
    rintro f ⟨N,hN⟩
    exact ⟨N,fun n hn => by change -(f n) = 0; rw [hN n hn,neg_zero]⟩

abbrev SequenceQuotient (A : Type u) [AddCommGroup A] := (ℕ → A) ⧸ eventuallyZero A

def sequenceMk {A : Type u} [AddCommGroup A] : (ℕ → A) →+ SequenceQuotient A :=
  QuotientAddGroup.mk' (eventuallyZero A)

theorem sequenceMk_surjective {A : Type u} [AddCommGroup A] :
    Function.Surjective (sequenceMk : (ℕ → A) →+ SequenceQuotient A) :=
  QuotientAddGroup.mk'_surjective _

theorem sequenceMk_eq_iff {A : Type u} [AddCommGroup A] (f g : ℕ → A) :
    sequenceMk f = sequenceMk g ↔ ∃ N : ℕ, ∀ n ≥ N, f n = g n := by
  rw [← sub_eq_zero,← map_sub]
  change ((f-g : ℕ → A) : SequenceQuotient A) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (∃ N : ℕ, ∀ n ≥ N, f n - g n = 0) ↔ _
  simp only [sub_eq_zero]

def sequenceDiagonal (A : Type u) [AddCommGroup A] : A →+ SequenceQuotient A :=
  sequenceMk.comp {
    toFun := fun a _ => a
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem sequenceDiagonal_injective (A : Type u) [AddCommGroup A] :
    Function.Injective (sequenceDiagonal A) := by
  intro x y h
  obtain ⟨N,hN⟩ := (sequenceMk_eq_iff (fun _ => x) (fun _ => y)).mp h
  exact hN N le_rfl

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure AdditiveStages (A : Type u) [AddCommGroup A] where
  level : ℕ → AddSubgroup A
  mono : Monotone level
  covers : ∀ x : A, ∃ n, x ∈ level n

namespace AdditiveStages
variable {A L : Type u} [AddCommGroup A] [AddCommGroup L]

def threadValue (S : AdditiveStages A) (e : ∀ n, S.level n →+ L) (x : A) (n : ℕ) : L := by
  classical
  exact if h : x ∈ S.level n then e n ⟨x,h⟩ else 0

theorem threadValue_in (S : AdditiveStages A) (e : ∀ n, S.level n →+ L)
    (x : A) (n : ℕ) (h : x ∈ S.level n) :
    S.threadValue e x n = e n ⟨x,h⟩ := by
  simp [threadValue,h]

def seqEmbedding (S : AdditiveStages A) (e : ∀ n, S.level n →+ L) :
    A →+ SequenceQuotient L where
  toFun x := sequenceMk (S.threadValue e x)
  map_zero' := by
    have he : S.threadValue e (0 : A) = 0 := funext (fun n => by
      rw [threadValue_in S e 0 n ((S.level n).zero_mem)]
      exact map_zero (e n))
    rw [he,map_zero]
  map_add' := by
    intro x y
    obtain ⟨n,hx⟩ := S.covers x
    obtain ⟨m,hy⟩ := S.covers y
    rw [← map_add,sequenceMk_eq_iff]
    refine ⟨max n m,?_⟩
    intro k hk
    have h₁ := S.mono ((le_max_left n m).trans hk) hx
    have h₂ := S.mono ((le_max_right n m).trans hk) hy
    change S.threadValue e (x+y) k = S.threadValue e x k + S.threadValue e y k
    rw [S.threadValue_in e (x+y) k ((S.level k).add_mem h₁ h₂),
      S.threadValue_in e x k h₁,S.threadValue_in e y k h₂]
    exact map_add (e k) ⟨x,h₁⟩ ⟨y,h₂⟩

theorem seqEmbedding_injective (S : AdditiveStages A) (e : ∀ n, S.level n →+ L)
    (he : ∀ n, Function.Injective (e n)) : Function.Injective (S.seqEmbedding e) := by
  intro x y h
  obtain ⟨n,hx⟩ := S.covers x
  obtain ⟨m,hy⟩ := S.covers y
  obtain ⟨p,hp⟩ := (sequenceMk_eq_iff _ _).mp h
  let k := max (max n m) p
  have h₁ : x ∈ S.level k := S.mono ((le_max_left n m).trans (le_max_left _ _)) hx
  have h₂ : y ∈ S.level k := S.mono ((le_max_right n m).trans (le_max_left _ _)) hy
  have hh := hp k (le_max_right _ _)
  rw [S.threadValue_in e x k h₁,S.threadValue_in e y k h₂] at hh
  exact congrArg Subtype.val (he k hh)
end AdditiveStages

theorem sequenceQuotient_card {A : Type u} [AddCommGroup A] {b : Cardinal.{u}}
    (hA : Cardinal.mk A ≤ b) : Cardinal.mk (SequenceQuotient A) ≤ b ^ ℵ₀ := by
  apply (Cardinal.mk_le_of_surjective (sequenceMk_surjective (A:=A))).trans
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
  exact Cardinal.power_le_power_right hA

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def integerAtom : ℤ →+ ULift.{u} RationalDivisibleAtom where
  toFun k := ⟨((k : ℚ),0)⟩
  map_zero' := by apply ULift.ext; ext <;> simp
  map_add' := by intro a b; apply ULift.ext; ext <;> simp

theorem integerAtom_injective : Function.Injective (integerAtom.{u}) := by
  intro a b h
  exact Int.cast_injective (congrArg (fun x : ULift.{u} RationalDivisibleAtom => x.down.1) h)

theorem denominator_clears (q : ℚ) : q.den • q = (q.num : ℚ) := by
  rw [nsmul_eq_mul,Rat.den_mul_eq_num]

theorem atom_clears (x : ULift.{u} RationalDivisibleAtom) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ (integerAtom.{u}).range := by
  obtain ⟨⟨q,c⟩⟩ := x
  obtain ⟨p,hp⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) c
  change rationalCircleProject p = c at hp
  subst c
  refine ⟨p.den * q.den,Nat.mul_pos p.den_pos q.den_pos,p.den • q.num,?_⟩
  apply ULift.ext
  apply Prod.ext
  · change ((p.den • q.num : ℤ) : ℚ) = (p.den * q.den) • q
    rw [Nat.mul_comm p.den q.den,mul_nsmul,denominator_clears]
    exact (map_nsmul (Int.castAddHom ℚ) p.den q.num)
  · change (0 : RationalCircleCarrier) = (p.den * q.den) • rationalCircleProject p
    have hz : rationalCircleProject (p.num : ℚ) = 0 := by
      change ((p.num : ℚ) : RationalCircleCarrier) = 0
      exact (QuotientAddGroup.eq_zero_iff (p.num : ℚ)).mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨p.num,by simp [zsmul_eq_mul]⟩)
    have hp0 : p.den • rationalCircleProject p = 0 := calc
      _ = rationalCircleProject (p.den • p) := (map_nsmul rationalCircleProject p.den p).symm
      _ = rationalCircleProject (p.num : ℚ) := congrArg rationalCircleProject (denominator_clears p)
      _ = 0 := hz
    rw [mul_nsmul,hp0,nsmul_zero]

def integerLattice (b : Cardinal.{u}) : (b.ord.ToType →₀ ℤ) →+ SmallDivisible b :=
  Finsupp.mapRange.addMonoidHom integerAtom

theorem integerLattice_injective (b : Cardinal.{u}) : Function.Injective (integerLattice b) :=
  Finsupp.mapRange_injective integerAtom (map_zero integerAtom) integerAtom_injective

theorem smallDivisible_clears {b : Cardinal.{u}} (f : SmallDivisible b) :
    ∃ n : ℕ, n.factorial • f ∈ (integerLattice b).range := by
  classical
  induction f using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | single_add i x g hi hx ih =>
    obtain ⟨n,hn,hx⟩ := atom_clears x
    obtain ⟨m,hm⟩ := ih
    refine ⟨max n m,?_⟩
    obtain ⟨k,hk⟩ := Nat.dvd_factorial hn (le_max_left n m)
    obtain ⟨u,hu⟩ := Nat.factorial_dvd_factorial (le_max_right n m)
    rw [nsmul_add]
    apply (integerLattice b).range.add_mem
    · obtain ⟨t,ht⟩ := hx
      have he : n • Finsupp.single i x ∈ (integerLattice b).range := by
        refine ⟨Finsupp.single i t,?_⟩
        change Finsupp.mapRange integerAtom (map_zero integerAtom) (Finsupp.single i t) =
          n • Finsupp.single i x
        rw [Finsupp.mapRange_single,ht]
        exact map_nsmul (Finsupp.singleAddHom i) n x
      rw [hk,mul_nsmul]
      exact (integerLattice b).range.nsmul_mem he k
    · rw [hu,mul_nsmul]
      exact (integerLattice b).range.nsmul_mem hm u

variable {A : Type u} [AddCommGroup A] {b : Cardinal.{u}}

def factorialStages (e : A →+ SmallDivisible b) : AdditiveStages A where
  level n := (integerLattice b).range.comap (n.factorial • e)
  mono := by
    intro m n h x hx
    change n.factorial • e x ∈ (integerLattice b).range
    change m.factorial • e x ∈ (integerLattice b).range at hx
    obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial h
    rw [hk,mul_nsmul]
    exact (integerLattice b).range.nsmul_mem hx k
  covers := fun x => smallDivisible_clears (e x)

def factorialStageProjection (e : A →+ SmallDivisible b) (n : ℕ) :
    (factorialStages e).level n →+ (b.ord.ToType →₀ ℤ) :=
  let f := integerLattice b
  let E := AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ H => integerLattice_injective b (congrArg Subtype.val H),f.rangeRestrict_surjective⟩
  E.symm.toAddMonoidHom.comp
    (((n.factorial • e).comp ((factorialStages e).level n).subtype).codRestrict f.range
      (fun x => x.property))

theorem factorialStageProjection_kernel {e : A →+ SmallDivisible b} (he : Function.Injective e) (n : ℕ)
    (x : (factorialStages e).level n) (hx : x ∈ (factorialStageProjection e n).ker) :
    n.factorial • x = 0 := by
  let f := integerLattice b
  let E := AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ H => integerLattice_injective b (congrArg Subtype.val H),f.rangeRestrict_surjective⟩
  have h : E.symm ⟨n.factorial • e x.val,x.property⟩ = 0 := AddMonoidHom.mem_ker.mp hx
  have hh := congrArg E h
  rw [E.apply_symm_apply,map_zero] at hh
  apply Subtype.ext
  apply he
  change e (n.factorial • x.val) = e 0
  rw [map_nsmul,map_zero]
  exact congrArg (fun a : (integerLattice b).range => a.val) hh

end
end IU.Root.Ch17.JointGroups

end

section

universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {I : Type u} [LinearOrder I] (H : AddSubgroup (I →₀ ℤ))

def freeLatticeCut (i : I) : AddSubgroup H where
  carrier := {x | ∀ j, i < j → x.val j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy j hj => by
    change x.val j + y.val j = 0
    rw [hx j hj,hy j hj,add_zero]
  neg_mem' := fun {x} hx j hj => by
    change -(x.val j) = 0
    rw [hx j hj,neg_zero]

def freeLatticeCoeff (i : I) : freeLatticeCut H i →+ ℤ where
  toFun x := x.val.val i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The literal integer ideal with the same carrier as the actual coordinate-range subgroup. -/
private def coordinateIntegerIdeal (S : AddSubgroup ℤ) : Ideal ℤ where
  carrier := (S : Set ℤ)
  zero_mem' := S.zero_mem
  add_mem' := S.add_mem
  smul_mem' := fun a y hy => by
    change a * y ∈ S
    rw [← Int.zsmul_eq_mul]
    exact S.zsmul_mem hy a

private def coordinateIntegerGenerator (S : AddSubgroup ℤ) : S :=
  ⟨Submodule.IsPrincipal.generator (coordinateIntegerIdeal S),
    Submodule.IsPrincipal.generator_mem (coordinateIntegerIdeal S)⟩

private theorem coordinateIntegerGenerator_spans (S : AddSubgroup ℤ) (k : S) :
    ∃ m : ℤ, m • coordinateIntegerGenerator S = k := by
  let J := coordinateIntegerIdeal S
  have hk : (k : ℤ) ∈ J := k.property
  have hs : (k : ℤ) ∈ Ideal.span ({Submodule.IsPrincipal.generator J} : Set ℤ) := by
    rw [Ideal.span_singleton_generator J]
    exact hk
  obtain ⟨m,hm⟩ := Ideal.mem_span_singleton'.mp hs
  refine ⟨m,Subtype.ext ?_⟩
  change m • Submodule.IsPrincipal.generator J = (k : ℤ)
  exact (Int.zsmul_eq_mul m _).trans hm

def freeLatticeGenerator (i : I) : (freeLatticeCoeff H i).range :=
  coordinateIntegerGenerator (freeLatticeCoeff H i).range

theorem freeLatticeGenerator_spans (i : I) (k : (freeLatticeCoeff H i).range) :
    ∃ m : ℤ, m • freeLatticeGenerator H i = k :=
  coordinateIntegerGenerator_spans (freeLatticeCoeff H i).range k

def freeLatticePivot (i : I) : freeLatticeCut H i :=
  (freeLatticeGenerator H i).property.choose

theorem freeLatticePivot_coord (i : I) :
    (freeLatticePivot H i).val.val i = (freeLatticeGenerator H i).val :=
  (freeLatticeGenerator H i).property.choose_spec

theorem freeLatticePivot_above (i j : I) (h : i < j) :
    (freeLatticePivot H i).val.val j = 0 := (freeLatticePivot H i).property j h

theorem freeLatticePivot_multiple {i : I} (x : freeLatticeCut H i) :
    ∃ k : ℤ, x.val.val i = k • (freeLatticePivot H i).val.val i := by
  obtain ⟨k,hk⟩ := freeLatticeGenerator_spans H i ((freeLatticeCoeff H i).rangeRestrict x)
  exact ⟨k,by rw [freeLatticePivot_coord]; exact (congrArg Subtype.val hk).symm⟩

abbrev FreePivotIndex := {i : I // (freeLatticeGenerator H i).val ≠ 0}

def freeLatticeMap : (FreePivotIndex H →₀ ℤ) →+ H :=
  Finsupp.liftAddHom (fun i : FreePivotIndex H => zmultiplesHom H (freeLatticePivot H i.val).val)

theorem freeLatticeMap_single (i : FreePivotIndex H) (k : ℤ) :
    freeLatticeMap H (Finsupp.single i k) = k • (freeLatticePivot H i.val).val :=
  Finsupp.liftAddHom_apply_single _ _ _

end
end IU.Root.Ch17.JointGroups

end

section

universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {I : Type u} [LinearOrder I] (H : AddSubgroup (I →₀ ℤ))

theorem freeLatticeMap_eval_leading (v : FreePivotIndex H →₀ ℤ) (i : FreePivotIndex H)
    (hi : ∀ j ∈ v.support, j.val ≤ i.val) :
    (freeLatticeMap H v).val i.val = (v i) * (freeLatticeGenerator H i.val).val := by
  classical
  have E : freeLatticeMap H v =
      v.sum (fun (j : FreePivotIndex H) k => k • (freeLatticePivot H j.val).val) := rfl
  rw [E]
  let t : H →+ ℤ :=
    { toFun x := x.val i.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change t (v.sum _) = _
  rw [Finsupp.sum,map_sum,Finset.sum_eq_single i]
  · change (v i) • (freeLatticePivot H i.val).val.val i.val = _
    rw [freeLatticePivot_coord,zsmul_eq_mul]
    rfl
  · intro j hj hne
    change (v j) • (freeLatticePivot H j.val).val.val i.val = 0
    rw [freeLatticePivot_above H _ _
      (lt_of_le_of_ne (hi j hj) (fun h => hne (Subtype.ext h))),smul_zero]
  · intro hic
    rw [Finsupp.notMem_support_iff.mp hic]
    simp

theorem freeLatticeMap_injective : Function.Injective (freeLatticeMap H) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have hn' : v.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hn (Finsupp.support_eq_empty.mp h))
  let i := v.support.max' hn'
  have hi : i ∈ v.support := Finset.max'_mem _ _
  have hle : ∀ j ∈ v.support, j.val ≤ i.val := fun j hj =>
    Finset.le_max' _ _ hj
  have h := freeLatticeMap_eval_leading H v i hle
  rw [hv] at h
  have hm : (v i) * (freeLatticeGenerator H i.val).val = 0 := h.symm
  have hz := (mul_eq_zero.mp hm).resolve_right i.property
  exact (Finsupp.mem_support_iff.mp hi) hz

theorem freeLatticeMap_surjective [WellFoundedLT I] : Function.Surjective (freeLatticeMap H) := by
  classical
  have below (j : I) (x : H) (hn : x.val.support.Nonempty) (hj : x.val.support.max' hn = j) :
      ∃ z, freeLatticeMap H z = x := by
    induction j using WellFoundedLT.induction generalizing x with
    | ind j ih =>
      have hjS : j ∈ x.val.support := hj ▸ Finset.max'_mem _ _
      have hxj : x.val j ≠ 0 := Finsupp.mem_support_iff.mp hjS
      have hcut : x ∈ freeLatticeCut H j := by
        intro k hk
        apply Finsupp.notMem_support_iff.mp
        intro hm
        exact (not_le_of_gt hk) (hj ▸ Finset.le_max' _ _ hm)
      obtain ⟨a,ha⟩ := freeLatticePivot_multiple H (⟨x,hcut⟩ : freeLatticeCut H j)
      have hp : (freeLatticeGenerator H j).val ≠ 0 := by
        intro hp₀
        rw [freeLatticePivot_coord,hp₀,smul_zero] at ha
        exact hxj ha
      let i : FreePivotIndex H := ⟨j,hp⟩
      let r := x - a • (freeLatticePivot H j).val
      have hr (k : I) (hjk : j ≤ k) : r.val k = 0 := by
        change x.val k - a • (freeLatticePivot H j).val.val k = 0
        rcases eq_or_lt_of_le hjk with rfl | hk
        · exact sub_eq_zero.mpr ha
        · rw [hcut k hk,freeLatticePivot_above H _ _ hk,smul_zero,sub_zero]
      obtain ⟨w,hw⟩ : ∃ w, freeLatticeMap H w = r := by
        by_cases hr₀ : r = 0
        · exact ⟨0,by rw [map_zero,hr₀]⟩
        · have hrn : r.val.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
            (fun h => hr₀ (Subtype.ext (Finsupp.support_eq_empty.mp h)))
          let k := r.val.support.max' hrn
          have hk : k < j := lt_of_not_ge (fun h => (Finsupp.mem_support_iff.mp
            (Finset.max'_mem _ hrn)) (hr k h))
          exact ih k hk r hrn rfl
      refine ⟨w + Finsupp.single i a,?_⟩
      rw [map_add,hw,freeLatticeMap_single]
      exact sub_add_cancel _ _
  intro x
  by_cases hx : x = 0
  · exact ⟨0,by rw [map_zero,hx]⟩
  · have hn : x.val.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hx (Subtype.ext (Finsupp.support_eq_empty.mp h)))
    exact below _ x hn rfl

def freeSubgroupOfIntegralFinsupp [WellFoundedLT I] : (FreePivotIndex H →₀ ℤ) ≃+ H :=
  AddEquiv.ofBijective (freeLatticeMap H) ⟨freeLatticeMap_injective H,freeLatticeMap_surjective H⟩

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem factorialStage_splits {A : Type u} [AddCommGroup A] {b : Cardinal.{u}}
    {e : A →+ SmallDivisible b} (he : Function.Injective e) (n : ℕ) :
    ∃ (J : Type u) (K : AddSubgroup ((factorialStages e).level n)),
      Nonempty ((K × (J →₀ ℤ)) ≃+ (factorialStages e).level n) ∧
      Cardinal.mk J ≤ b ∧ ∀ x : K, n.factorial • x = 0 := by
  let p := factorialStageProjection e n
  let J := FreePivotIndex p.range
  let F := freeSubgroupOfIntegralFinsupp p.range
  let P := F.symm.toAddMonoidHom.comp p.rangeRestrict
  have hs : Function.Surjective P := F.symm.surjective.comp p.rangeRestrict_surjective
  obtain ⟨s,hs⟩ := freeQuotient_section P hs
  refine ⟨J,P.ker,⟨splitAbelianQuotient P s hs⟩,
    (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b),?_⟩
  intro x
  have h : F.symm (p.rangeRestrict x.val) = 0 := AddMonoidHom.mem_ker.mp x.property
  have hp : p.rangeRestrict x.val = 0 := F.symm.injective (h.trans (map_zero F.symm).symm)
  have hp₀ : x.val ∈ p.ker := AddMonoidHom.mem_ker.mpr (congrArg Subtype.val hp)
  exact Subtype.ext (factorialStageProjection_kernel he n x.val hp₀)

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure StageCyclicPresentation (A : Type u) [AddCommGroup A] (S : AdditiveStages A) (a : Cardinal.{u}) where
  I : ℕ → Type u
  small : ∀ n, Cardinal.mk (I n) ≤ a
  ord : ∀ n, I n → ℕ
  iso : ∀ n, (⨁ x, IntCyclic (ord n x)) ≃+ S.level n

namespace StageCyclicPresentation
variable {A D : Type u} [AddCommGroup A] [AddCommGroup D] {S : AdditiveStages A} {a : Cardinal.{u}}

def gen (Q : StageCyclicPresentation A S a) (n : ℕ) (i : Q.I n) : S.level n :=
  Q.iso n (DirectSum.of (fun i => IntCyclic (Q.ord n i)) i (intCyclicOne (Q.ord n i)))

theorem gen_killed (Q : StageCyclicPresentation A S a) (n : ℕ) (i : Q.I n) :
    (Q.ord n i : ℤ) • Q.gen n i = 0 := by
  unfold gen
  rw [← map_zsmul,← map_zsmul,intCyclicOne_annihilated,map_zero,map_zero]
end StageCyclicPresentation

end
end IU.Root.Ch17.JointGroups

end

section

universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem cyclic_embeds_atom (A : Type u) [AddCommGroup A] (hA : IsAddCyclic A) :
    ∃ f : A →+ ULift.{u} RationalDivisibleAtom, Function.Injective f := by
  obtain ⟨⟨x,hx⟩⟩ := hA
  let e := zmultiplesHom A x
  have he : Function.Surjective e := hx
  let z := rationalOrderTag (addOrderOf x)
  let F := zmultiplesHom (ULift.{u} RationalDivisibleAtom) ⟨z⟩
  have hker : e.ker = F.ker := by
    ext n
    change n • x = 0 ↔ n • ULift.up z = 0
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero]
    have hz : (n • ULift.up.{u} z = 0) ↔ n • z = 0 :=
      ⟨fun H => congrArg ULift.down H,fun H => ULift.ext H⟩
    rw [hz,← addOrderOf_dvd_iff_zsmul_eq_zero,rationalOrderTag_order]
  let E := QuotientAddGroup.liftEquiv e.ker he rfl
  let g := (QuotientAddGroup.lift e.ker F hker.le).comp E.symm.toAddMonoidHom
  exact ⟨g,((QuotientAddGroup.injective_lift_iff e.ker F hker.le).mpr hker).comp E.symm.injective⟩

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem embeds_small_divisible (A : Type u) [AddCommGroup A] {b : Cardinal.{u}} (hA : Cardinal.mk A ≤ b) :
    ∃ f : A →+ SmallDivisible b, Function.Injective f := by
  classical
  obtain ⟨S,hS,hcyc,hess⟩ := exists_essential_cyclic_sum A
  let F (i : S) : AddSubgroup A := i.val.toAddSubgroup
  have hF : iSupIndep F := (iSupIndep_map_orderIso_iff
    (AddSubgroup.toIntSubmodule : AddSubgroup A ≃o Submodule ℤ A)).mp
      ((sSupIndep_iff S).mp hS)
  have hidx : Cardinal.mk S ≤ b :=
    (Cardinal.mk_le_of_injective (fun (i j : S) he => Subtype.ext
      (((hcyc i.val i.property).choose_spec.symm.trans
        (congrArg (fun x : A => AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x)) he)).trans
          (hcyc j.val j.property).choose_spec))).trans hA
  let eI : S ↪ b.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp
    (hidx.trans_eq (Cardinal.mk_ord_toType b).symm))
  let P : (⨁ i : S, F i) →+ A := DFinsupp.sumAddHom fun i => (F i).subtype
  have hp : Function.Injective P := hF.dfinsuppSumAddHom_injective
  have hrange : P.range = (sSup S).toAddSubgroup := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      induction v using DirectSum.induction_on with
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | of i x =>
        change (DFinsupp.sumAddHom (fun i => (F i).subtype) (DFinsupp.single i x)) ∈ _
        rw [DFinsupp.sumAddHom_single]
        exact le_sSup i.property x.property
      | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    · change sSup S ≤ AddSubgroup.toIntSubmodule P.range
      refine sSup_le (fun i hi x hx => ?_)
      exact ⟨DFinsupp.single ⟨i,hi⟩ (⟨x,hx⟩ : F ⟨i,hi⟩),DFinsupp.sumAddHom_single _ _ _⟩
  have hc (i : S) : IsAddCyclic (F i) := by
    obtain ⟨x,hx⟩ := hcyc i i.property
    have hFi : F i = AddSubgroup.zmultiples x :=
      (congrArg Submodule.toAddSubgroup hx).symm
    rw [hFi]
    refine ⟨⟨⟨x,AddSubgroup.mem_zmultiples x⟩,?_⟩⟩
    rintro ⟨y,hy⟩
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨k,Subtype.ext hk⟩
  choose f hf using fun i => cyclic_embeds_atom (F i) (hc i)
  let J : (⨁ i : S, F i) →+ SmallDivisible b :=
    (Finsupp.embDomain.addMonoidHom eI).comp
      (finsuppAddEquivDFinsupp.symm.toAddMonoidHom.comp (DirectSum.map f))
  have hJ : Function.Injective J := (Finsupp.embDomain_injective eI).comp
    (finsuppAddEquivDFinsupp.symm.injective.comp ((DirectSum.map_injective f).mpr hf))
  let eP := AddEquiv.ofBijective P.rangeRestrict
    ⟨fun _ _ h => hp (congrArg Subtype.val h),P.rangeRestrict_surjective⟩
  let fP : P.range →+ SmallDivisible b := J.comp eP.symm.toAddMonoidHom
  have hfP : Function.Injective fP := hJ.comp eP.symm.injective
  obtain ⟨g,hg⟩ := divisible_extend_subgroup P.range fP
  refine ⟨g,(injective_iff_map_eq_zero g).mpr ?_⟩
  have hd : Disjoint (AddSubgroup.toIntSubmodule g.ker) (sSup S) := by
    apply disjoint_iff_inf_le.mpr
    intro x hx
    have hk : g x = 0 := AddMonoidHom.mem_ker.mp hx.1
    have hR : x ∈ P.range := hrange.symm ▸ hx.2
    let y : P.range := ⟨x,hR⟩
    have hy : y = 0 := hfP (by rw [← hg y,hk,map_zero])
    exact (congrArg Subtype.val hy : x = 0)
  intro x hx
  have he := hess (AddSubgroup.toIntSubmodule g.ker) hd
  have hmem : x ∈ AddSubgroup.toIntSubmodule g.ker := AddMonoidHom.mem_ker.mpr hx
  simpa only [Submodule.mem_bot] using (he ▸ hmem : x ∈ (⊥ : Submodule ℤ A))

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def intCyclicZeroEquiv : IntCyclic 0 ≃+ ℤ := by
  have H : AddSubgroup.zmultiples (0 : ℤ) = ⊥ := by
    ext x
    rw [AddSubgroup.mem_zmultiples_iff]
    simp [eq_comm]
  change (ℤ ⧸ AddSubgroup.zmultiples (0 : ℤ)) ≃+ ℤ
  rw [H]
  exact QuotientAddGroup.quotientBot

theorem cyclicDecompAt_integralFree {I : Type u} {b : Cardinal.{u}} (hI : Cardinal.mk I ≤ b) :
    CyclicDecompAt (I →₀ ℤ) b := by
  classical
  refine ⟨I,fun _ => 0,hI,⟨?_⟩⟩
  exact (directSumComponentEquiv (fun _ : I => intCyclicZeroEquiv)).trans finsuppAddEquivDFinsupp.symm

theorem abelian_has_cyclic_stages {A : Type u} [AddCommGroup A] {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hA : Cardinal.mk A ≤ a) :
    ∃ S : AdditiveStages A, Nonempty (StageCyclicPresentation A S a) := by
  obtain ⟨f,hf⟩ := embeds_small_divisible A hA
  let S := factorialStages f
  have hEach (n : ℕ) : CyclicDecompAt (S.level n) a := by
    obtain ⟨I,K,⟨E⟩,hI,hK⟩ := factorialStage_splits hf n
    have hcard : Cardinal.mk K ≤ a :=
      (Cardinal.mk_subtype_le _).trans ((Cardinal.mk_subtype_le _).trans hA)
    have ht := bounded_torsion_cyclicDecompAt n.factorial (Nat.factorial_pos n) ha K hcard hK
    exact cyclicDecompAt_congr E (cyclicDecompAt_prod ha ht (cyclicDecompAt_integralFree hI))
  choose I ord hi H using hEach
  exact ⟨S,⟨⟨I,hi,ord,fun n => Classical.choice (H n)⟩⟩⟩

end
end IU.Root.Ch17.JointGroups

end

#print axioms IU.Root.Ch17.JointGroups.abelian_has_cyclic_stages
