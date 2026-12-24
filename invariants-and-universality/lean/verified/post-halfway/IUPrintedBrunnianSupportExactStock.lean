module
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section
namespace InvariantsUniversality.Deletion
universe u v

variable (I : Type u) (G : Type v) [DecidableEq I] [Group G]

/-- Finite coordinate restrictions; every word is literally fixed on some finite support. -/
structure FiniteCuts where
  cut : Finset I → G →* G
  cutInter : ∀ s t x,cut s (cut t x)=cut (s∩t) x
  cutEmpty : ∀ x,cut ∅ x=1
  boundedSupport : ∀ x,∃ s,cut s x=x

variable {I G}

namespace FiniteCuts

variable (D : FiniteCuts I G)

def brunnian (S : Finset I) : Subgroup G where
  carrier := {x | D.cut S x=x ∧ ∀ i∈S,D.cut (S.erase i) x=1}
  one_mem' := ⟨map_one _,fun _ _=>map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx,hxr⟩ ⟨hy,hyr⟩
    exact ⟨by rw [map_mul,hx,hy],fun i hi=>by rw [map_mul,hxr i hi,hyr i hi,mul_one]⟩
  inv_mem' := by
    rintro x ⟨hx,hxr⟩
    exact ⟨by rw [map_inv,hx],fun i hi=>by rw [map_inv,hxr i hi,inv_one]⟩

theorem brunnian_read (S : Finset I) (x : G) :
    x∈D.brunnian S ↔ D.cut S x=x ∧ ∀ i∈S,D.cut (S.erase i) x=1 := Iff.rfl

theorem cut_of_subset {s t : Finset I} (h : s⊆t) (x : G) :
    D.cut t (D.cut s x)=D.cut s x := by
  rw [D.cutInter,Finset.inter_eq_right.mpr h]

theorem cut_comm (s t : Finset I) (x : G) :
    D.cut s (D.cut t x)=D.cut t (D.cut s x) := by
  rw [D.cutInter,D.cutInter,Finset.inter_comm]

def Invariant (K : Subgroup G) : Prop :=
  ∀ s x,x∈K → D.cut s x∈K

def localGenerators (K : Subgroup G) (c : ℕ) : Set G :=
  {x | ∃ s,0<s.card ∧ s.card≤c ∧ x∈K ∧ x∈D.brunnian s}

theorem localGenerators_in_kernel (K : Subgroup G) (c : ℕ) :
    D.localGenerators K c ⊆ ↑K :=
  fun _ ⟨_,_,_,hx,_⟩=>hx

theorem eliminate_on_roster {S : Finset I} {K H : Subgroup G}
    (hK : D.Invariant K)
    (hH : ∀ i∈S,∀ x∈K,D.cut S x=x → D.cut (S.erase i) x∈H)
    (T : Finset I) (hTS : T⊆S) (x : G) (hx : x∈K) (hS : D.cut S x=x) :
    ∃ y, y∈K ∧ (D.cut S y=y) ∧ (∀ i∈T,D.cut (S.erase i) y=1) ∧ (y∈H → x∈H) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨x,hx,hS,by simp,id⟩
  | @insert i T _ ih =>
    have hi : i∈S := hTS (Finset.mem_insert_self _ _)
    have hT : T⊆S := fun j hj=>hTS (Finset.mem_insert_of_mem hj)
    obtain ⟨z,hz,hzS,hzT,hzH⟩ := ih hT
    let e := D.cut (S.erase i) z
    let y := z*e⁻¹
    have heH : e∈H := hH i hi z hz hzS
    have heK : e∈K := hK _ _ hz
    have heS : D.cut S e=e := D.cut_of_subset (Finset.erase_subset _ _) z
    refine ⟨y,K.mul_mem hz (K.inv_mem heK),?_,?_,?_⟩
    · change D.cut S (z*e⁻¹)=z*e⁻¹
      rw [map_mul,map_inv,hzS,heS]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · change D.cut (S.erase j) (z*e⁻¹)=1
        rw [map_mul,map_inv,show D.cut (S.erase j) z=e from rfl,
           show D.cut (S.erase j) e=e from D.cut_of_subset (fun _ h=>h) z,mul_inv_cancel]
      · have hze : D.cut (S.erase j) e=1 := by
          change D.cut (S.erase j) (D.cut (S.erase i) z)=1
          rw [D.cut_comm,hzT j hj,map_one]
        change D.cut (S.erase j) (z*e⁻¹)=1
        rw [map_mul,map_inv,hze,hzT j hj,inv_one,mul_one]
    · intro hy
      apply hzH
      have h := H.mul_mem hy heH
      change (z*e⁻¹)*e∈H at h
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using h

/-- This is the exact noncommutative support induction, independently of how
    the absence of large Brunnian words is obtained. -/
theorem kernel_le_closure_local (K : Subgroup G) (c : ℕ)
    (hK : D.Invariant K) (hHigher : ∀ s,c<s.card → D.brunnian s=⊥) :
    K ≤ Subgroup.closure (D.localGenerators K c) := by
  let H := Subgroup.closure (D.localGenerators K c)
  have hS (S : Finset I) : ∀ x∈K,D.cut S x=x → x∈H := by
    refine Finset.strongInductionOn S ?_
    intro S ih x hx hX
    have hErase (i : I) (hi : i∈S) (z : G) (hz : z∈K) (_ : D.cut S z=z) :
        D.cut (S.erase i) z∈H :=
      ih (S.erase i) (Finset.erase_ssubset hi) _ (hK _ _ hz) (D.cut_of_subset (fun _ h=>h) z)
    obtain ⟨y,hy,hyS,hyE,hyX⟩ := D.eliminate_on_roster hK hErase S (fun _ h=>h) x hx hX
    apply hyX
    by_cases h0 : S.card=0
    · have hEmpty : S=∅ := Finset.card_eq_zero.mp h0
      rw [hEmpty,D.cutEmpty] at hyS
      rw [←hyS]
      exact H.one_mem
    · have hbr : y∈D.brunnian S := ⟨hyS,hyE⟩
      by_cases hc : S.card≤c
      · exact Subgroup.subset_closure ⟨S,Nat.pos_of_ne_zero h0,hc,hy,hbr⟩
      · rw [hHigher _ (Nat.lt_of_not_ge hc)] at hbr
        have hy1 : y=1 := hbr
        rw [hy1]
        exact H.one_mem
  intro x hx
  obtain ⟨S,hSx⟩ := D.boundedSupport x
  exact hS S x hx hSx

theorem kernel_eq_local_normalClosure (K : Subgroup G) [K.Normal] (c : ℕ)
    (hK : D.Invariant K) (hHigher : ∀ s,c<s.card → D.brunnian s=⊥) :
    K=Subgroup.normalClosure (D.localGenerators K c) := by
  apply le_antisymm
  · exact (D.kernel_le_closure_local K c hK hHigher).trans
      Subgroup.closure_le_normalClosure
  · exact Subgroup.normalClosure_le_normal (D.localGenerators_in_kernel K c)

end FiniteCuts
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.FiniteCuts.kernel_eq_local_normalClosure

@[expose] public section
namespace InvariantsUniversality.Deletion
universe u v
noncomputable section

variable {I : Type u} {G : Type v} [DecidableEq I] [Group G]

/-- The actual printed origin of a coordinate system: a generating family and one
    valid deletion endomorphism per label, with no simultaneous-cut axiom. -/
structure DeletableGenerators (I : Type u) (G : Type v) [DecidableEq I] [Group G] where
  gen : I → G
  genTop : Subgroup.closure (Set.range gen)=⊤
  drop : I → G →* G
  readDrop : ∀ i j,drop i (gen j)=if j=i then 1 else gen j

namespace DeletableGenerators

variable (D : DeletableGenerators I G)

def wordEval : FreeGroup I →* G := FreeGroup.lift D.gen

theorem wordEval_gen (i : I) : D.wordEval (FreeGroup.of i)=D.gen i :=
  FreeGroup.lift_apply_of

theorem wordEval_surj : Function.Surjective D.wordEval :=
  FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr D.genTop

theorem ext_on_gen (f g : G→*G) (h : ∀ i,f (D.gen i)=g (D.gen i)) : f=g := by
  have he : f.comp D.wordEval=g.comp D.wordEval := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply,D.wordEval_gen] using h i
  ext x
  obtain ⟨w,rfl⟩ := D.wordEval_surj x
  exact congrArg (fun F : FreeGroup I→*G=>F w) he

def dropList : List I → G→*G
  | [] => MonoidHom.id G
  | i::L => (D.drop i).comp (dropList L)

theorem dropList_gen (L : List I) (j : I) :
    D.dropList L (D.gen j)=if j∈L then 1 else D.gen j := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [dropList,MonoidHom.comp_apply,ih,List.mem_cons]
    by_cases h : j∈L
    · rw [ite_eq_left h,map_one,ite_eq_left (Or.inr h)]
    · rw [ite_eq_right h,D.readDrop]
      by_cases e : j=i
      · rw [ite_eq_left e,ite_eq_left (Or.inl e)]
      · rw [ite_eq_right e,ite_eq_right (not_or.mpr ⟨e,h⟩)]

theorem word_support (w : FreeGroup I) :
    ∃ s : Finset I,∀ f g : FreeGroup I→*G,
      (∀ i∈s,f (FreeGroup.of i)=g (FreeGroup.of i)) → f w=g w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅,fun f g _=> (map_one f).trans (map_one g).symm⟩
  | of i => exact ⟨{i},fun _ _ h=>h i (Finset.mem_singleton_self _)⟩
  | inv_of i ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s,fun f g hf=>by rw [map_inv,map_inv,hs f g hf]⟩
  | mul x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s∪t,fun f g h=>by rw [map_mul,map_mul,
      hs f g (fun i hi=>h i (Finset.mem_union_left _ hi)),ht f g (fun i hi=>h i (Finset.mem_union_right _ hi))]⟩

def retainedWord (s : Finset I) : FreeGroup I→*G :=
  FreeGroup.lift (fun i=>if i∈s then D.gen i else 1)

theorem retainedWord_gen (s : Finset I) (i : I) :
    D.retainedWord s (FreeGroup.of i)=if i∈s then D.gen i else 1 :=
  FreeGroup.lift_apply_of

theorem wordEval_ker_le_retained (s : Finset I) :
    D.wordEval.ker ≤ (D.retainedWord s).ker := by
  intro w hw
  obtain ⟨T,hT⟩ := word_support (G:=G) w
  let L := (T\s).toList
  have h : D.retainedWord s w=(D.dropList L).comp D.wordEval w := by
    apply hT
    intro i hi
    rw [D.retainedWord_gen,MonoidHom.comp_apply,D.wordEval_gen,D.dropList_gen]
    have hMem : i∈L ↔ i∉s := by simp [L,Finset.mem_sdiff,hi]
    by_cases h : i∈s
    · rw [ite_eq_left h,ite_eq_right (fun hh=>(hMem.mp hh) h)]
    · rw [ite_eq_right h,ite_eq_left (hMem.mpr h)]
  change D.retainedWord s w=1
  simpa only [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hw,map_one] using h

def restrict (s : Finset I) : G→*G :=
  (QuotientGroup.lift D.wordEval.ker (D.retainedWord s) (D.wordEval_ker_le_retained s)).comp
    (QuotientGroup.quotientKerEquivOfSurjective D.wordEval D.wordEval_surj).symm.toMonoidHom

theorem restrict_eval (s : Finset I) (w : FreeGroup I) :
    D.restrict s (D.wordEval w)=D.retainedWord s w := by
  let E := QuotientGroup.quotientKerEquivOfSurjective D.wordEval D.wordEval_surj
  have hE : E (QuotientGroup.mk' D.wordEval.ker w)=D.wordEval w := rfl
  change QuotientGroup.lift D.wordEval.ker (D.retainedWord s) (D.wordEval_ker_le_retained s) (E.symm (D.wordEval w))=_
  rw [←hE,MulEquiv.symm_apply_apply]
  rfl

theorem restrict_gen (s : Finset I) (i : I) :
    D.restrict s (D.gen i)=if i∈s then D.gen i else 1 := by
  calc
    _ = D.restrict s (D.wordEval (FreeGroup.of i)) := congrArg (D.restrict s) (D.wordEval_gen i).symm
    _ = _ := by rw [D.restrict_eval,D.retainedWord_gen]

theorem restrict_inter_hom (s t : Finset I) :
    (D.restrict s).comp (D.restrict t)=D.restrict (s∩t) := by
  apply D.ext_on_gen
  intro i
  rw [MonoidHom.comp_apply,D.restrict_gen,D.restrict_gen]
  by_cases hs : i∈s <;> by_cases ht : i∈t <;> simp [hs,ht,D.restrict_gen]

theorem restrict_empty_hom : D.restrict ∅=1 := by
  apply D.ext_on_gen
  intro i
  simp [D.restrict_gen]

theorem restrict_finite_support (x : G) : ∃ s,D.restrict s x=x := by
  obtain ⟨w,rfl⟩ := D.wordEval_surj x
  obtain ⟨s,hs⟩ := word_support (G:=G) w
  refine ⟨s,?_⟩
  rw [D.restrict_eval]
  exact hs _ _ (fun i hi=>by rw [D.retainedWord_gen,ite_eq_left hi,D.wordEval_gen])

def finiteCuts : FiniteCuts I G where
  cut := D.restrict
  cutInter s t x := congrArg (fun f : G→*G=>f x) (D.restrict_inter_hom s t)
  cutEmpty x := congrArg (fun f : G→*G=>f x) D.restrict_empty_hom
  boundedSupport := D.restrict_finite_support

theorem restrict_drop_agrees (S : Finset I) (i : I) :
    (D.drop i).comp (D.restrict S)=D.restrict (S.erase i) := by
  apply D.ext_on_gen
  intro j
  rw [MonoidHom.comp_apply,D.restrict_gen,D.restrict_gen]
  by_cases h : j=i
  · subst j
    by_cases hs : i∈S <;> simp [hs,D.readDrop]
  · by_cases hs : j∈S <;> simp [hs,h,D.readDrop]

theorem brunnian_iff_actual_single_deletions (S : Finset I) (x : G) :
    x∈D.finiteCuts.brunnian S ↔ D.restrict S x=x ∧ ∀ i∈S,D.drop i x=1 := by
  rw [D.finiteCuts.brunnian_read S x]
  change (D.restrict S x=x ∧ ∀ i∈S,D.restrict (S.erase i) x=1) ↔ _
  have e (i : I) (h : D.restrict S x=x) : D.drop i x=D.restrict (S.erase i) x := by
    nth_rw 1 [←h]
    exact congrArg (fun f : G→*G=>f x) (D.restrict_drop_agrees S i)
  exact ⟨fun ⟨h,hD⟩=>⟨h,fun i hi=>(e i h).trans (hD i hi)⟩,
    fun ⟨h,hD⟩=>⟨h,fun i hi=>(e i h).symm.trans (hD i hi)⟩⟩

theorem single_invariant_iff_finiteCuts (K : Subgroup G) :
    (∀ i x,x∈K → D.drop i x∈K) ↔ D.finiteCuts.Invariant K := by
  constructor
  · intro h s x hx
    have hL (L : List I) (x : G) (hx : x∈K) : D.dropList L x∈K := by
      induction L with
      | nil => exact hx
      | cons i L ih => exact h i _ ih
    obtain ⟨w,rfl⟩ := D.wordEval_surj x
    obtain ⟨T,hT⟩ := word_support (G:=G) w
    let L := (T\s).toList
    change D.restrict s (D.wordEval w)∈K
    rw [D.restrict_eval]
    have he : D.retainedWord s w=(D.dropList L).comp D.wordEval w := by
      apply hT
      intro i hi
      rw [D.retainedWord_gen,MonoidHom.comp_apply,D.wordEval_gen,D.dropList_gen]
      have hMem : i∈L ↔ i∉s := by simp [L,Finset.mem_sdiff,hi]
      by_cases h : i∈s
      · rw [ite_eq_left h,ite_eq_right (fun hh=>(hMem.mp hh) h)]
      · rw [ite_eq_right h,ite_eq_left (hMem.mpr h)]
    rw [he]
    exact hL L _ hx
  · intro h i x hx
    obtain ⟨S,hS⟩ := D.restrict_finite_support x
    have he := congrArg (fun f : G→*G=>f x) (D.restrict_drop_agrees S i)
    change D.drop i (D.restrict S x)=D.restrict (S.erase i) x at he
    rw [hS] at he
    rw [he]
    exact h _ _ hx

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.finiteCuts

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement
universe u v w
noncomputable section

variable {I : Type u} {G : Type v} {H : Type w} [Group G] [Group H] [DecidableEq I]

def centralLayer (G : Type v) [Group G] : ℕ→Subgroup G
  | 0 => ⊤
  | n+1 => ⁅centralLayer G n,(⊤ : Subgroup G)⁆

instance centralLayer_normal (n : ℕ) : (centralLayer G n).Normal := by
  induction n with
  | zero =>
      change (⊤ : Subgroup G).Normal
      infer_instance
  | succ n ih =>
      let _ := ih
      change (⁅centralLayer G n,(⊤ : Subgroup G)⁆ : Subgroup G).Normal
      infer_instance

theorem centralLayer_map_le (f : G→*H) (n : ℕ) :
    (centralLayer G n).map f ≤ centralLayer H n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    change (⁅centralLayer G n,(⊤ : Subgroup G)⁆).map f ≤ ⁅centralLayer H n,(⊤ : Subgroup H)⁆
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih le_top

namespace DeletableGenerators

variable (D : DeletableGenerators I G)

/-- An actual simple commutator of weight n+1, with its finitely many input labels. -/
def simpleWord : (n : ℕ) → (Fin (n+1)→I) → G
  | 0, v => D.gen (v 0)
  | n+1, v => ⁅simpleWord n (fun i=>v i.castSucc),D.gen (v (Fin.last (n+1)))⁆

theorem simpleWord_mem_layer (n : ℕ) (v : Fin (n+1)→I) :
    D.simpleWord n v∈centralLayer G n := by
  induction n with
  | zero => exact Subgroup.mem_top _
  | succ n ih =>
    exact Subgroup.commutator_mem_commutator (ih (fun i=>v i.castSucc)) (Subgroup.mem_top _)

theorem simpleWord_snoc (n : ℕ) (v : Fin (n+1)→I) (i : I) :
    D.simpleWord (n+1) (Fin.snoc (α:=fun _=>I) v i)=⁅D.simpleWord n v,D.gen i⁆ := by
  change ⁅D.simpleWord n (fun j=>Fin.snoc (α:=fun _=>I) v i j.castSucc),D.gen (Fin.snoc (α:=fun _=>I) v i (Fin.last (n+1)))⁆=_
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

theorem simpleWord_transfer (n : ℕ) (v : Fin (n+1)→I) (f g : G→*H)
    (h : ∀ i,f (D.gen (v i))=g (D.gen (v i))) :
    f (D.simpleWord n v)=g (D.simpleWord n v) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    change f ⁅D.simpleWord n (fun i=>v i.castSucc), D.gen (v (Fin.last (n+1)))⁆ = _
    rw [simpleWord,map_commutatorElement,map_commutatorElement,
      ih (fun i=>v i.castSucc) (fun i=>h i.castSucc),h (Fin.last (n+1))]

theorem commutes_of_gen (f : G→*H) (x : H) (h : ∀ i,Commute x (f (D.gen i))) (y : G) :
    Commute x (f y) := by
  obtain ⟨w,rfl⟩ := D.wordEval_surj y
  induction w using FreeGroup.induction_on with
  | one => rw [map_one,map_one]; exact Commute.one_right x
  | of i => rw [D.wordEval_gen]; exact h i
  | inv_of i hi => rw [map_inv,map_inv]; exact hi.inv_right
  | mul a b ha hb => rw [map_mul,map_mul]; exact ha.mul_right hb

theorem layer_eq_normalClosure_simpleWords (n : ℕ) :
    centralLayer G n=Subgroup.normalClosure (Set.range (D.simpleWord n)) := by
  induction n with
  | zero =>
    have he : Set.range (D.simpleWord 0)=Set.range D.gen := by
      ext x
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨v 0,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨fun _=>i,rfl⟩
    change ⊤=_
    rw [he]
    exact le_antisymm (D.genTop ▸ Subgroup.closure_le_normalClosure) le_top
  | succ n ih =>
    let N := Subgroup.normalClosure (Set.range (D.simpleWord (n+1)))
    let f := QuotientGroup.mk' N
    have hgen (v : Fin (n+1)→I) (i : I) : Commute (f (D.simpleWord n v)) (f (D.gen i)) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [←map_commutatorElement f,←D.simpleWord_snoc n v i]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨_,rfl⟩)
    have hc (v : Fin (n+1)→I) : f (D.simpleWord n v)∈Subgroup.center (G⧸N) := by
      rw [Subgroup.mem_center_iff]
      intro x
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N x
      exact (D.commutes_of_gen f _ (hgen v) x).eq.symm
    have hL : centralLayer G n ≤ (Subgroup.center (G⧸N)).comap f := by
      rw [ih]
      exact Subgroup.normalClosure_le_normal (by rintro _ ⟨v,rfl⟩; exact hc v)
    apply le_antisymm
    · change ⁅centralLayer G n,(⊤ : Subgroup G)⁆ ≤ N
      rw [Subgroup.commutator_le]
      intro x hx y _
      apply (QuotientGroup.eq_one_iff _).mp
      change f ⁅x,y⁆ = 1
      rw [map_commutatorElement]
      have hz : f x∈Subgroup.center (G⧸N) := hL hx
      exact (commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp hz (f y)).symm))
    · exact Subgroup.normalClosure_le_normal (by rintro _ ⟨v,rfl⟩; exact D.simpleWord_mem_layer _ v)

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.layer_eq_normalClosure_simpleWords

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement
universe u v
noncomputable section

variable {I : Type u} {G : Type v} [Group G] [DecidableEq I]

abbrev LayerQuotient (G : Type v) [Group G] (n : ℕ) := G ⧸ centralLayer G (n+1)

def layerQuotientMap (n : ℕ) : G→*LayerQuotient G n := QuotientGroup.mk' _

def grade (G : Type v) [Group G] (n : ℕ) : Subgroup (LayerQuotient G n) :=
  (centralLayer G n).map (layerQuotientMap n)

theorem grade_le_center (n : ℕ) : grade G n≤Subgroup.center (LayerQuotient G n) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (centralLayer G (n+1)) y
  apply Eq.symm
  apply commutatorElement_eq_one_iff_mul_comm.mp
  change ⁅layerQuotientMap n x,layerQuotientMap n z⁆=1
  rw [←map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top _))

instance gradeCommGroup (n : ℕ) : CommGroup ↥(grade G n) :=
  { (grade G n).toGroup with
    mul_comm := fun x y=>Subtype.ext ((Subgroup.mem_center_iff.mp (grade_le_center n y.property)) x.val) }

def gradeElem (n : ℕ) (x : G) (hx : x∈centralLayer G n) : grade G n :=
  ⟨layerQuotientMap n x,⟨x,hx,rfl⟩⟩

theorem gradeElem_eq_one_iff (n : ℕ) (x : G) (hx : x∈centralLayer G n) :
    gradeElem n x hx=1 ↔ x∈centralLayer G (n+1) := by
  constructor
  · intro e
    exact (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val e)
  · intro e
    exact Subtype.ext ((QuotientGroup.eq_one_iff _).mpr e)

theorem endo_preserves_layer (f : G→*G) (n : ℕ) (x : G) (hx : x∈centralLayer G n) :
    f x∈centralLayer G n :=
  centralLayer_map_le f n ⟨x,hx,rfl⟩

def gradeEndo (f : G→*G) (n : ℕ) : grade G n→*grade G n :=
  let q := QuotientGroup.map (centralLayer G (n+1)) (centralLayer G (n+1)) f
    (endo_preserves_layer f (n+1))
  (q.comp (grade G n).subtype).codRestrict (grade G n) (by
    rintro ⟨_,⟨x,hx,rfl⟩⟩
    exact ⟨f x,endo_preserves_layer f n x hx,rfl⟩)

theorem gradeEndo_elem (f : G→*G) (n : ℕ) (x : G) (hx : x∈centralLayer G n) :
    gradeEndo f n (gradeElem n x hx)=gradeElem n (f x) (endo_preserves_layer f n x hx) := rfl

theorem gradeEndo_commute {f g : G→*G} (n : ℕ) (h : ∀ x,f (g x)=g (f x))
    (x : grade G n) : gradeEndo f n (gradeEndo g n x)=gradeEndo g n (gradeEndo f n x) := by
  obtain ⟨_,⟨x,hx,rfl⟩⟩ := x
  simp only [show (⟨layerQuotientMap n x,⟨x,hx,rfl⟩⟩ : grade G n)=gradeElem n x hx from rfl,gradeEndo_elem]
  apply Subtype.ext
  change layerQuotientMap n (f (g x)) = layerQuotientMap n (g (f x))
  rw [h]

namespace DeletableGenerators

variable (D : DeletableGenerators I G)

def gradeWord (n : ℕ) (v : Fin (n+1)→I) : grade G n :=
  gradeElem n (D.simpleWord n v) (D.simpleWord_mem_layer n v)

theorem grade_eq_closure_images (n : ℕ) :
    grade G n=Subgroup.closure (Set.range (fun v=>layerQuotientMap n (D.simpleWord n v))) := by
  let K := Subgroup.closure (Set.range (fun v=>layerQuotientMap n (D.simpleWord n v)))
  have hK : K≤grade G n := by
    change Subgroup.closure _≤grade G n
    rw [Subgroup.closure_le]
    rintro _ ⟨v,rfl⟩
    exact (D.gradeWord n v).property
  let _ : K.Normal := Subgroup.normal_of_le_center (hK.trans (grade_le_center n))
  apply le_antisymm _ hK
  change (centralLayer G n).map (layerQuotientMap n)≤K
  rw [Subgroup.map_le_iff_le_comap,D.layer_eq_normalClosure_simpleWords]
  exact Subgroup.normalClosure_le_normal (by rintro _ ⟨v,rfl⟩; exact Subgroup.subset_closure ⟨v,rfl⟩)

theorem grade_words_detect_identity (n : ℕ) (F : grade G n→*grade G n)
    (h : ∀ v,F (D.gradeWord n v)=1) (x : grade G n) : F x=1 := by
  have hle : grade G n ≤ F.ker.map (grade G n).subtype := by
    apply (D.grade_eq_closure_images n).le.trans
    rw [Subgroup.closure_le]
    rintro _ ⟨v,rfl⟩
    exact ⟨D.gradeWord n v,h v,rfl⟩
  obtain ⟨y,hy,he⟩ := hle x.property
  exact (Subtype.ext he : y=x) ▸ hy

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.grade_words_detect_identity

@[expose] public section
namespace InvariantsUniversality.Deletion
universe u v
noncomputable section

namespace CommutativeDescent

variable {I : Type u} {C : Type v} [CommGroup C]

def difference (f : C→*C) : C→*C where
  toFun x := x*(f x)⁻¹
  map_one' := by rw [map_one,inv_one,mul_one]
  map_mul' x y := by
    simp only [map_mul,mul_inv_rev]
    ac_rfl

def foldDifference (f : I→C→*C) : List I → (C→*C)
  | [] => MonoidHom.id C
  | i::L => (difference (f i)).comp (foldDifference f L)

theorem foldDifference_comm (f : I→C→*C) (g : C→*C)
    (h : ∀ i x,g (f i x)=f i (g x)) (L : List I) (x : C) :
    g (foldDifference f L x)=foldDifference f L (g x) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [foldDifference,MonoidHom.comp_apply,difference,MonoidHom.coe_mk,OneHom.coe_mk,
      map_mul,map_inv,h i,ih]

theorem foldDifference_eq_self (f : I→C→*C) (L : List I) (x : C)
    (h : ∀ i∈L,f i x=1) : foldDifference f L x=x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change foldDifference f L x*(f i (foldDifference f L x))⁻¹=x
    rw [ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)),h i (List.mem_cons_self),inv_one,mul_one]

theorem foldDifference_eq_one_of_fixed (f : I→C→*C) (i : I)
    (hComm : ∀ j x,f i (f j x)=f j (f i x)) (L : List I) (hi : i∈L) (x : C) (hx : f i x=x) :
    foldDifference f L x=1 := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · change foldDifference f L x*(f i (foldDifference f L x))⁻¹=1
      rw [foldDifference_comm f (f i) hComm,hx,mul_inv_cancel]
    · change foldDifference f L x*(f j (foldDifference f L x))⁻¹=1
      rw [ih hi,map_one,inv_one,mul_one]

end CommutativeDescent

variable {I : Type u} {G : Type v} [Group G] [DecidableEq I]

namespace DeletableGenerators

variable (D : DeletableGenerators I G)

def gradeCut (n : ℕ) (S : Finset I) : grade G n→*grade G n :=
  gradeEndo (D.restrict S) n

theorem gradeCut_comm (n : ℕ) (S T : Finset I) (x : grade G n) :
    D.gradeCut n S (D.gradeCut n T x)=D.gradeCut n T (D.gradeCut n S x) :=
  gradeEndo_commute n (D.finiteCuts.cut_comm S T) x

theorem erase_off_word_support (n : ℕ) (v : Fin (n+1)→I) (S : Finset I) {i : I}
    (hi : i∉Finset.univ.image v) :
    D.restrict (S.erase i) (D.restrict S (D.simpleWord n v))=D.restrict S (D.simpleWord n v) := by
  have he := congrArg (fun f : G→*G=>f (D.simpleWord n v)) (D.restrict_inter_hom (S.erase i) S)
  change D.restrict (S.erase i) (D.restrict S (D.simpleWord n v))=
    D.restrict ((S.erase i)∩S) (D.simpleWord n v) at he
  rw [Finset.inter_eq_left.mpr (Finset.erase_subset _ _)] at he
  rw [he]
  apply D.simpleWord_transfer
  intro j
  have hn : v j≠i := fun h=>hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩)
  rw [D.restrict_gen,D.restrict_gen]
  simp [Finset.mem_erase,hn]

theorem erase_off_gradeWord_support (n : ℕ) (v : Fin (n+1)→I) (S : Finset I) {i : I}
    (hi : i∉Finset.univ.image v) :
    D.gradeCut n (S.erase i) (D.gradeCut n S (D.gradeWord n v))=D.gradeCut n S (D.gradeWord n v) := by
  apply Subtype.ext
  change layerQuotientMap n (D.restrict (S.erase i) (D.restrict S (D.simpleWord n v)))=
    layerQuotientMap n (D.restrict S (D.simpleWord n v))
  rw [D.erase_off_word_support n v S hi]

theorem folded_cut_on_grade_is_trivial (n : ℕ) (S : Finset I) (hS : n+1<S.card)
    (x : grade G n) :
    CommutativeDescent.foldDifference (fun i=>D.gradeCut n (S.erase i)) S.toList (D.gradeCut n S x)=1 := by
  let f := CommutativeDescent.foldDifference (fun i=>D.gradeCut n (S.erase i)) S.toList
  apply D.grade_words_detect_identity n (f.comp (D.gradeCut n S)) _ x
  intro v
  have hsmall : (Finset.univ.image v).card≤n+1 := by
    exact Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])
  obtain ⟨i,hi,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (hsmall.trans_lt hS)
  exact CommutativeDescent.foldDifference_eq_one_of_fixed _
    i (fun j y=>D.gradeCut_comm n (S.erase i) (S.erase j) y) S.toList
    (Finset.mem_toList.mpr hi) _ (D.erase_off_gradeWord_support n v S hout)

theorem brunnian_in_next_layer (n : ℕ) (S : Finset I) (hS : n+1<S.card)
    (x : G) (hx : x∈D.finiteCuts.brunnian S) (hn : x∈centralLayer G n) :
    x∈centralLayer G (n+1) := by
  obtain ⟨hFixed,hErase⟩ := (D.finiteCuts.brunnian_read S x).mp hx
  let y := gradeElem n x hn
  have e : D.gradeCut n S y=y := by
    apply Subtype.ext
    change layerQuotientMap n (D.restrict S x)=layerQuotientMap n x
    rw [show D.restrict S x=x from hFixed]
  have eR (i : I) (hi : i∈S.toList) : D.gradeCut n (S.erase i) y=1 := by
    apply Subtype.ext
    change layerQuotientMap n (D.restrict (S.erase i) x)=1
    rw [show D.restrict (S.erase i) x=1 from hErase i (Finset.mem_toList.mp hi),map_one]
  have h := D.folded_cut_on_grade_is_trivial n S hS y
  rw [e,CommutativeDescent.foldDifference_eq_self _ _ _ eR] at h
  exact (gradeElem_eq_one_iff n x hn).mp h

theorem brunnian_in_layer (c : ℕ) (S : Finset I) (hS : c<S.card) (x : G)
    (hx : x∈D.finiteCuts.brunnian S) : x∈centralLayer G c := by
  induction c with
  | zero => exact Subgroup.mem_top _
  | succ c ih => exact D.brunnian_in_next_layer c S hS x hx (ih (Nat.lt_of_succ_lt hS))

theorem brunnian_above_nilpotencyClass (c : ℕ) (hc : centralLayer G c=⊥)
    (S : Finset I) (hS : c<S.card) : D.finiteCuts.brunnian S=⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have h := D.brunnian_in_layer c S hS x hx
  rwa [hc] at h

theorem deletionKernel_generated_by_low_support (c : ℕ) (hc : centralLayer G c=⊥) (K : Subgroup G) [K.Normal]
    (hK : D.finiteCuts.Invariant K) : K=Subgroup.normalClosure (D.finiteCuts.localGenerators K c) :=
  D.finiteCuts.kernel_eq_local_normalClosure K c hK (D.brunnian_above_nilpotencyClass c hc)

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.brunnian_above_nilpotencyClass
#print axioms InvariantsUniversality.Deletion.DeletableGenerators.deletionKernel_generated_by_low_support

@[expose] public section
namespace InvariantsUniversality.Deletion
open scoped commutatorElement
universe u v w
noncomputable section

variable {I : Type u} {G : Type v} {H : Type w} [Group G] [Group H] [DecidableEq I]

theorem subgroup_fg_map {P : Subgroup G} (h : P.FG) (f : G→*H) : (P.map f).FG := by
  obtain ⟨s,rfl,hs⟩ := (Subgroup.fg_iff P).mp h
  exact (Subgroup.fg_iff _).mpr ⟨f '' s,(f.map_closure s).symm,hs.image f⟩

theorem subgroup_fg_of_kernel_and_image (f : G→*H) (P : Subgroup G)
    (hP : (P⊓f.ker).FG) (hI : (P.map f).FG) : P.FG := by
  obtain ⟨S,hS,hs⟩ := (Subgroup.fg_iff _).mp hI
  obtain ⟨T,hT,ht⟩ := (Subgroup.fg_iff _).mp hP
  have hSS : ∀ i : S,∃ x∈P,f x=i.val := by
    intro i
    have hi : i.val∈P.map f := hS ▸ Subgroup.subset_closure i.property
    exact hi
  choose lift hLift hVal using hSS
  let _ := hs.fintype
  let W := Set.range lift ∪ T
  let A := Subgroup.closure W
  have hAW₁ : ∀ i,lift i∈A := fun i=>Subgroup.subset_closure (Or.inl ⟨i,rfl⟩)
  have hAW₂ : P⊓f.ker ≤ A := by
    rw [←hT,Subgroup.closure_le]
    exact fun _ hx=>Subgroup.subset_closure (Or.inr hx)
  have hAP : A ≤ P := by
    rw [Subgroup.closure_le]
    rintro x (⟨i,rfl⟩|hx)
    exact hLift i
    exact (show x∈P⊓f.ker from hT ▸ Subgroup.subset_closure hx).1
  have hMaps : P.map f ≤ A.map f := by
    rw [←hS,Subgroup.closure_le]
    intro y hy
    exact ⟨lift ⟨y,hy⟩,hAW₁ ⟨y,hy⟩,hVal ⟨y,hy⟩⟩
  have hA : A=P := by
    apply le_antisymm hAP
    intro x hx
    obtain ⟨y,hy,he⟩ := hMaps (show f x∈P.map f from ⟨x,hx,rfl⟩)
    have hk : x*y⁻¹∈P⊓f.ker := by
      refine ⟨P.mul_mem hx (P.inv_mem (hAP hy)),?_⟩
      change f (x*y⁻¹)=1
      rw [map_mul,map_inv,he,mul_inv_cancel]
    have e := A.mul_mem (hAW₂ hk) hy
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using e
  exact (Subgroup.fg_iff _).mpr ⟨W,hA,(Set.finite_range _).union ht⟩

theorem subgroup_fg_of_fg_commGroup {C : Type v} [CommGroup C] [Group.FG C] (P : Subgroup C) :
    P.FG := by
  let _ : AddGroup.FG (Additive C) := GroupFG.iff_add_fg.mp inferInstance
  let _ : Module.Finite ℤ (Additive C) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let A : AddSubgroup (Additive C) := P.toAddSubgroup
  have h : A.toIntSubmodule.FG := IsNoetherian.noetherian _
  apply (Subgroup.fg_iff_add_fg P).mpr
  simpa only [AddSubgroup.toIntSubmodule_toAddSubgroup] using (Submodule.fg_iff_addSubgroup_fg _).mp h

namespace DeletableGenerators

variable (D : DeletableGenerators I G)

include D in
theorem grade_fg [Finite I] (n : ℕ) : Group.FG (grade G n) := by
  apply (Group.fg_iff_subgroup_fg _).mpr
  exact (Subgroup.fg_iff _).mpr
    ⟨Set.range (fun v=>layerQuotientMap n (D.simpleWord n v)),(D.grade_eq_closure_images n).symm,Set.finite_range _⟩

include D in
theorem subgroup_fg_at_lower_layer [Finite I] (d n : ℕ) (hbot : centralLayer G (n+d)=⊥)
    (P : Subgroup G) (hP : P≤centralLayer G n) : P.FG := by
  induction d generalizing n P with
  | zero =>
    have e : P=⊥ := le_antisymm (hP.trans_eq hbot) bot_le
    rw [e]
    exact Subgroup.FG.bot
  | succ d ih =>
    let f := layerQuotientMap (G:=G) n
    have eK : f.ker=centralLayer G (n+1) := QuotientGroup.ker_mk' _
    have eD : centralLayer G (n+1+d)=⊥ := by
      simpa only [Nat.succ_add,←Nat.add_succ] using hbot
    have hK : (P⊓f.ker).FG := ih (n+1) eD _ (inf_le_right.trans_eq eK)
    have hP' : P.map f ≤ grade G n := Subgroup.map_mono hP
    let Q := (P.map f).subgroupOf (grade G n)
    let _ := D.grade_fg n
    have hQ := subgroup_fg_of_fg_commGroup Q
    have hm : Q.map (grade G n).subtype=P.map f := by
      rw [Subgroup.subgroupOf_map_subtype,inf_eq_left.mpr hP']
    exact subgroup_fg_of_kernel_and_image f P hK (hm ▸ subgroup_fg_map hQ _)

include D in
theorem all_subgroups_fg_of_finite_nilpotence [Finite I] (c : ℕ) (hc : centralLayer G c=⊥)
    (P : Subgroup G) : P.FG :=
  D.subgroup_fg_at_lower_layer c 0 (by simpa only [Nat.zero_add] using hc) P le_top

def localGen (S : Finset I) (i : S) : (D.restrict S).range :=
  ⟨D.gen i,⟨D.gen i,by rw [D.restrict_gen,ite_eq_left i.property]⟩⟩

theorem localGen_generates (S : Finset I) :
    Subgroup.closure (Set.range (D.localGen S))=⊤ := by
  let f := (D.restrict S).rangeRestrict
  let C := Subgroup.closure (Set.range (D.localGen S))
  have hAll (w : FreeGroup I) : f (D.wordEval w)∈C := by
    induction w using FreeGroup.induction_on with
    | one => rw [map_one,map_one]; exact C.one_mem
    | of i =>
      rw [D.wordEval_gen]
      by_cases hi : i∈S
      · have e : f (D.gen i)=D.localGen S ⟨i,hi⟩ := by
          apply Subtype.ext
          change D.restrict S (D.gen i)=D.gen i
          rw [D.restrict_gen,ite_eq_left hi]
        rw [e]
        exact Subgroup.subset_closure ⟨⟨i,hi⟩,rfl⟩
      · have e : f (D.gen i)=1 := by
          apply Subtype.ext
          change D.restrict S (D.gen i)=1
          rw [D.restrict_gen,ite_eq_right hi]
        rw [e]
        exact C.one_mem
    | inv_of i hi => rw [map_inv,map_inv]; exact C.inv_mem hi
    | mul a b ha hb => rw [map_mul,map_mul]; exact C.mul_mem ha hb
  apply le_antisymm le_top
  intro x _
  obtain ⟨x,hx⟩ := x
  obtain ⟨w,hw⟩ := hx
  have e : (⟨x,⟨w,hw⟩⟩ : (D.restrict S).range)=f w := Subtype.ext hw.symm
  rw [e]
  obtain ⟨w,rfl⟩ := D.wordEval_surj w
  exact hAll w

def markedLocal (S : Finset I) : DeletableGenerators S (D.restrict S).range where
  gen := D.localGen S
  genTop := D.localGen_generates S
  drop i :=
    ((D.restrict (S.erase i)).comp (D.restrict S).range.subtype).codRestrict (D.restrict S).range (by
      intro x
      exact ⟨D.restrict (S.erase i) x.val,D.finiteCuts.cut_of_subset (Finset.erase_subset _ _) _⟩)
  readDrop i j := by
    apply Subtype.ext
    change D.restrict (S.erase i) (D.gen j)= (if j=i then 1 else D.localGen S j).val
    rw [D.restrict_gen]
    by_cases h : j=i
    · subst j; simp
    · have he : (j : I)≠(i : I) := fun e=>h (Subtype.ext e)
      have hm : (j : I)∈S.erase (i : I) := Finset.mem_erase.mpr ⟨he,j.property⟩
      rw [ite_eq_left hm,ite_eq_right h]
      rfl

theorem finiteLocalSubgroup_fg (c : ℕ) (hc : centralLayer G c=⊥) (S : Finset I)
    (P : Subgroup G) (hP : P≤(D.restrict S).range) : P.FG := by
  let Q := (D.restrict S).range
  have hcQ : centralLayer Q c=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have he := centralLayer_map_le Q.subtype c (show x.val∈(centralLayer Q c).map Q.subtype from ⟨x,hx,rfl⟩)
    rw [hc] at he
    exact Subtype.ext he
  have h := (D.markedLocal S).all_subgroups_fg_of_finite_nilpotence c hcQ (P.subgroupOf Q)
  have he : (P.subgroupOf Q).map Q.subtype=P := by
    rw [Subgroup.subgroupOf_map_subtype,inf_eq_left.mpr hP]
  exact he ▸ subgroup_fg_map h _

theorem printed_brunnian_support_lemma (c : ℕ) (hc : centralLayer G c=⊥)
    (K : Subgroup G) [K.Normal] (hK : ∀ i x,x∈K → D.drop i x∈K) :
    (∀ S,c<S.card → D.finiteCuts.brunnian S=⊥) ∧
      K=Subgroup.normalClosure (D.finiteCuts.localGenerators K c) ∧
      (∀ S P,P≤(D.restrict S).range → P.FG) :=
  ⟨D.brunnian_above_nilpotencyClass c hc,D.deletionKernel_generated_by_low_support c hc K ((D.single_invariant_iff_finiteCuts K).mp hK),
    D.finiteLocalSubgroup_fg c hc⟩

end DeletableGenerators
end
end InvariantsUniversality.Deletion

#print axioms InvariantsUniversality.Deletion.DeletableGenerators.printed_brunnian_support_lemma
