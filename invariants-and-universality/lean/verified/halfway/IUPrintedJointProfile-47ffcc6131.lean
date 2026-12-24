import IUPrintedJointBlockRounding

open Set Function Ordinal Order Cardinal
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter1
noncomputable section
universe u v w

def PrintedColumnAdmissible {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u})
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J)
    (n : ℕ) (j : J→Ordinal.{u}) : Prop :=
  intervalAdmissible (a n) S T allowed j ∧ ∀ i∈Z n,j i=0

def PrintedArrayAdmissible {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u})
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J)
    (j : ℕ→J→Ordinal.{u}) : Prop :=
  (∀ n,PrintedColumnAdmissible a S T allowed Z n (j n)) ∧
  ∀ r,∃ b,allowed r b ∧ ∀ m,tail (cut (j m) (T r)) (cut (j m) (S r))≤b

theorem printedColumn_zero {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u})
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J)
    (zero : ∀ r,allowed r 0) (n : ℕ) : PrintedColumnAdmissible a S T allowed Z n (fun _=>0) := by
  refine ⟨⟨fun _=>zero_le,fun r=>?_⟩,fun _ _=>rfl⟩
  rw [cut_zero,cut_zero,tail,Ordinal.sub_self]
  exact zero r

/-- Each scalar column really extends to a joint feasible array by
putting zero on the other columns, with the same actual rule bank. -/
theorem printedColumn_extend_by_zero {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u})
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J)
    (zero : ∀ r,allowed r 0) (n : ℕ) (j : J→Ordinal.{u})
    (hj : PrintedColumnAdmissible a S T allowed Z n j) :
    ∃ w,PrintedArrayAdmissible a S T allowed Z w ∧ w n=j := by
  let w (m : ℕ) := if m=n then j else fun _=>0
  refine ⟨w,⟨?_,?_⟩,by simp [w]⟩
  · intro m
    by_cases e : m=n
    · subst m
      simpa only [w,ite_eq_left rfl] using hj
    · simpa only [w,ite_eq_right e] using printedColumn_zero a S T allowed Z zero m
  · intro r
    refine ⟨tail (cut j (T r)) (cut j (S r)),hj.1.2 r,?_⟩
    intro m
    by_cases e : m=n
    · rw [show w m=j from ite_eq_left e]
    · rw [show w m=(fun _=>0) from ite_eq_right e,cut_zero,cut_zero,tail,Ordinal.sub_self]
      exact zero_le

theorem PrintedArrayAdmissible.rounded_endpointCaps
    {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u}) (B : ∀n,BlockTape (a n))
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J)
    (j : ℕ→J→Ordinal.{u}) (h : PrintedArrayAdmissible a S T allowed Z j) :
    ∀ r,∃ d,allowed r d ∧
      ∀ n,tail ((B n).round (cut (j n) (T r))) ((B n).round (cut (j n) (S r)))≤d := by
  intro r
  obtain ⟨d,hd,le⟩ := h.2 r
  refine ⟨d,hd,?_⟩
  intro n
  let s := cut (j n) (S r)
  let t := cut (j n) (T r)
  have list : ∀ x∈([s,t] : List Ordinal.{u}),x≤a n := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> exact cut_le_height (h.1 n).1.1 _
  obtain ⟨f,hf⟩ := printedBlockCollapse_finite (B n) J [s,t] list
  have sh := f.short s t
  rw [hf s (by simp),hf t (by simp)] at sh
  exact sh.trans (le n)

theorem printed_joint_rounding_with_supports
    {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u})
    (hc : ∀ n,Countable (Iio (a n))) (B : ∀n,BlockTape (a n))
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J)
    (down : ∀ k {s t},s≤t→allowed k t→allowed k s)
    (small : Cardinal.mk ↑(noMaxTargets T allowed)<Cardinal.lift.{v} printedBoundingNumber)
    (j : ℕ→J→Ordinal.{u}) (hj : ∀ n,PrintedColumnAdmissible a S T allowed Z n (j n))
    (cap : ∀ r,∃ d,allowed r d ∧
        ∀ n,tail ((B n).round (cut (j n) (T r))) ((B n).round (cut (j n) (S r)))≤d) :
    ∃ w,PrintedArrayAdmissible a S T allowed Z w ∧
      (∀ n i,w n i≤j n i) ∧
      (∀ n U,(B n).round (cut (w n) U)=(B n).round (cut (j n) U)) ∧
      ∀ n U,tail (a n) (cut (w n) U)=tail (a n) (cut (j n) U) := by
  obtain ⟨w,le,finite,keep,tail,un⟩ :=
    printed_joint_block_rounding a hc B S T allowed down small j (fun n=>(hj n).1) cap
  refine ⟨w,⟨fun n=>⟨finite n,?_⟩,?_⟩,le,keep,tail⟩
  · intro i hi
    exact ((le n i).trans_eq ((hj n).2 i hi)).antisymm zero_le
  · intro r
    obtain ⟨d,hd,hm⟩ := un r
    exact ⟨d,hd,fun n=>Ordinal.sub_le.2 (hm n)⟩

theorem BlockTape.compare_round_of_tail {a : Ordinal.{u}} (B : BlockTape a) (hB : B.cantor)
    {s t : Ordinal.{u}} (hs : s≤a) (ht : t≤a) (h : tail a t≤tail a s) :
    B.round s≤B.round t := by
  have ls := B.round_largest s
  have lt := B.round_largest t
  by_contra! bad
  have pos : 0<B.round s := zero_le.trans_lt bad
  have strict := (cantorEndpoint_iff_strict B hB).1 ⟨pos,ls.1⟩
  exact (strict.2.2 (B.round t) bad).not_ge (by simpa only [B.round_sameTail hs,B.round_sameTail ht] using h)

def printedScalarMinimum {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u})
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J)
    (n : ℕ) (U : Set J) : Ordinal.{u} :=
  minResidual (PrintedColumnAdmissible a S T allowed Z n) (a n) U

theorem printedScalarMinimum_eq_array_minimum {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u})
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J) (zero : ∀ r,allowed r 0)
    (n : ℕ) (U : Set J) :
    printedScalarMinimum a S T allowed Z n U =
      sInf ((fun j : ℕ→J→Ordinal.{u}=>tail (a n) (cut (j n) U)) '' {j | PrintedArrayAdmissible a S T allowed Z j}) := by
  unfold printedScalarMinimum minResidual
  congr 1
  ext w
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨j',hj',eq⟩ := printedColumn_extend_by_zero a S T allowed Z zero n j hj
    exact ⟨j',hj',congrArg (fun f : J→Ordinal.{u}=>tail (a n) (cut f U)) eq⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j n,hj.1 n,rfl⟩

/-- Actual maximal attainable rounded endpoint on each request; its
existence follows from one attained scalar ordinal minimum. -/
theorem printedScalarEndpointProfile_exists {J : Type v} {I : Type w}
    (a : ℕ→Ordinal.{u}) (B : ∀n,BlockTape (a n)) (hB : ∀n,(B n).cantor)
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J) (zero : ∀ r,allowed r 0)
    (n : ℕ) (U : Set J) :
    ∃ q,(∃ v,PrintedColumnAdmissible a S T allowed Z n v ∧ q=(B n).round (cut v U)) ∧
      (∀ v,PrintedColumnAdmissible a S T allowed Z n v→(B n).round (cut v U)≤q) ∧
      tail (a n) q=printedScalarMinimum a S T allowed Z n U := by
  obtain ⟨p,hp,pr⟩ := minResidual_attained ⟨_,printedColumn_zero a S T allowed Z zero n⟩ (a n) U
  refine ⟨(B n).round (cut p U),⟨p,hp,rfl⟩,?_,?_⟩
  · intro v hv
    exact (B n).compare_round_of_tail (hB n) (cut_le_height hv.1.1 U) (cut_le_height hp.1.1 U)
      (pr.symm ▸ minResidual_le hv (a n) U)
  · exact ((B n).round_sameTail (cut_le_height hp.1.1 U)).trans pr

noncomputable def printedScalarEndpointProfile {J : Type v} {I : Type w}
    (a : ℕ→Ordinal.{u}) (B : ∀n,BlockTape (a n)) (hB : ∀n,(B n).cantor)
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J) (zero : ∀ r,allowed r 0)
    (n : ℕ) (U : Set J) : Ordinal.{u} :=
  (printedScalarEndpointProfile_exists a B hB S T allowed Z zero n U).choose

/-- The numerical equivalence of the joint-attainment assertion, with
the literal maximal scalar profiles and exact supports. Necessity does
not assume a cardinal bound; sufficiency uses the same rounding
witness as the exact Chapter 18 result. -/
theorem printed_joint_extremal_profile_characterization
    {J : Type v} {I : Type w} (a : ℕ→Ordinal.{u}) (hc : ∀ n,Countable (Iio (a n)))
    (B : ∀n,BlockTape (a n)) (hB : ∀n,(B n).cantor)
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop) (Z : ℕ→Set J)
    (down : ∀ k {s t},s≤t→allowed k t→allowed k s) (zero : ∀ r,allowed r 0) :
    let q := printedScalarEndpointProfile a B hB S T allowed Z zero
    let D := printedScalarMinimum a S T allowed Z
    let joint := ∃ w,PrintedArrayAdmissible a S T allowed Z w ∧ ∀ n U,tail (a n) (cut (w n) U)=D n U
    let scalar := ∀ n,∃ v,PrintedColumnAdmissible a S T allowed Z n v ∧ ∀ U,tail (a n) (cut v U)=D n U
    let caps := ∀ r,∃ d,allowed r d ∧ ∀ n,tail (q n (T r)) (q n (S r))≤d
    (joint→scalar∧caps) ∧
      (Cardinal.mk ↑(noMaxTargets T allowed)<Cardinal.lift.{v} printedBoundingNumber → scalar∧caps→joint) := by
  let q := printedScalarEndpointProfile a B hB S T allowed Z zero
  let D := printedScalarMinimum a S T allowed Z
  have exactQ (n : ℕ) (v : J→Ordinal.{u}) (hv : PrintedColumnAdmissible a S T allowed Z n v)
      (ex : ∀ U,tail (a n) (cut v U)=D n U) (U : Set J) :
      (B n).round (cut v U)=q n U := by
    have spec := (printedScalarEndpointProfile_exists a B hB S T allowed Z zero n U).choose_spec
    have upper := spec.2.1 v hv
    obtain ⟨w,hw,hq⟩ := spec.1
    have e : tail (a n) (cut v U)≤tail (a n) (cut w U) :=
      (ex U).trans_le (minResidual_le hw (a n) U)
    have rev := (B n).compare_round_of_tail (hB n) (cut_le_height hw.1.1 U) (cut_le_height hv.1.1 U) e
    exact upper.antisymm (hq.trans_le rev)
  constructor
  · rintro ⟨w,hw,ex⟩
    refine ⟨fun n=>⟨w n,hw.1 n,ex n⟩,?_⟩
    intro r
    obtain ⟨d,hd,cap⟩ := hw.rounded_endpointCaps a B S T allowed Z w r
    exact ⟨d,hd,fun n=>by simpa only [exactQ n (w n) (hw.1 n) (ex n)] using cap n⟩
  · rintro small ⟨esc,cap⟩
    choose v hv ex using esc
    have caps : ∀ r,∃ d,allowed r d ∧ ∀ n,
        tail ((B n).round (cut (v n) (T r))) ((B n).round (cut (v n) (S r)))≤d := by
      intro r
      obtain ⟨d,hd,t⟩ := cap r
      exact ⟨d,hd,fun n=>by simpa only [exactQ n (v n) (hv n) (ex n)] using t n⟩
    obtain ⟨w,hw,_,_,wt⟩ := printed_joint_rounding_with_supports a hc B S T allowed Z down small v hv caps
    exact ⟨w,hw,fun n U=>(wt n U).trans (ex n U)⟩

#print axioms printedColumn_extend_by_zero
#print axioms printedScalarMinimum_eq_array_minimum
#print axioms printed_joint_extremal_profile_characterization
end
end InvariantsUniversality.Chapter1
