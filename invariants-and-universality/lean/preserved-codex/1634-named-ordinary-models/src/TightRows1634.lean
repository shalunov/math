import GPanel1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

variable {R A' R' D' S' : ZFSet.{u}}

theorem Form.sheet (k : Form P ∅ A R D S) : Sheet A R D S ∈ P.locked.carrier := by
  have u := k.mem
  rw [P.last.carrier] at u
  exact (pair_mem_prod.mp u).2

theorem Form.locks (k : Form P ∅ A R D S) (h : Form P ∅ A' R' D' S')
    (m : pair (Sheet A R D S) (Sheet A' R' D' S') ∈ P.locked.orderCode) :
    Locks b A R A' R' ∧ Locks b D S D' S' :=
  (k.extract h ((P.last.order ⟨_,k.add⟩ ⟨_,h.add⟩ ⟨_,k.sheet⟩ ⟨_,h.sheet⟩).mpr
    ⟨P.add.refl _,m⟩)).2

include B in
theorem Form.under (k : Form P ∅ A R D S) (h : Form P ∅ A' R' D' S')
    (m : Locks b A R A' R') (n : Locks b D S D' S') :
    pair (Sheet A R D S) (Sheet A' R' D' S') ∈ P.locked.orderCode :=
  ((P.last.order ⟨_,k.add⟩ ⟨_,h.add⟩ ⟨_,k.sheet⟩ ⟨_,h.sheet⟩).mp
    (k.le B h (P.add.refl _) m n)).2

theorem Locks.between (m : Locks b D S D' S') (j : D' ⊆ A) (k : S' ⊆ R) (l : R ⊆ S) :
    Locks b A R D' S' :=
  ⟨j,k,fun _ h _ t n _ f => ⟨fun v => (m.2.2 _ h _ t n _ f).mp ⟨l v.1,l v.2⟩,
    fun v => ⟨k v.1,k v.2⟩⟩⟩

include B in
theorem Form.meet_point (k : Form P ∅ A R D S)
    (m : pair p (Sheet A R D S) ∈ P.locked.orderCode) (u : i ∈ D) (w : j ∈ D)
    (ne : i ≠ j) (l : InThin M p i z) (h : InThin M p j z) : pair i z ∈ S := by
  obtain ⟨_,_,_,_,rfl,f⟩ := sheet_form B P (pair_mem_prod.mp (P.locked.order_sub m)).1
  have y := at_sheet l
  have zb := (pair_mem_prod.mp (f.second.2.2.1 y)).2
  exact (((f.locks k m).2.2.2 _ u _ w ne _ zb).mp ⟨y,at_sheet h⟩).1

structure Overlap (T U : GPanel C) (p : ZFSet.{u}) : Prop where
  left : pair p T.base ∈ P.locked.orderCode
  right : pair p U.base ∈ P.locked.orderCode
  narrow : ∀ i ∈ T.D ∪ U.D, ∀ j ∈ T.D ∪ U.D, i ≠ j → ∀ z, InThin M p i z →
    InThin M p j z → z ∈ T.d ∪ U.d

theorem Overlap.lower (k : Overlap T U p) (h : pair q p ∈ P.locked.orderCode) :
    pair q T.base ∈ P.locked.orderCode ∧ pair q U.base ∈ P.locked.orderCode :=
  ⟨order_mid P.locked h k.left, order_mid P.locked h k.right⟩

include B v in
theorem tight_rows (m : pair q T.base ∈ P.locked.orderCode)
    (n : pair q U.base ∈ P.locked.orderCode) :
    ∃ p ∈ P.locked.carrier, ∀ y, pair y p ∈ P.locked.orderCode → Overlap T U y := by
  obtain ⟨A,R,D,S,rfl,f⟩ := sheet_form B P (pair_mem_prod.mp (P.locked.order_sub m)).1
  obtain ⟨lt,ht⟩ := f.locks T.form m
  obtain ⟨lu,hu⟩ := f.locks U.form n
  have sub : T.S ∪ U.S ⊆ S :=
    fun _ t => (mem_union.mp t).elim (fun t => ht.2.1 t) (fun t => hu.2.1 t)
  have k : Form P ∅ A R (T.D ∪ U.D) (T.S ∪ U.S) :=
    ⟨f.add,f.outer,f.top,B.space.union T.form.inner U.form.inner,B.space.union T.form.thin U.form.thin,
      f.first,plain_tier B v T.form.inner T.form.thin U.form.inner U.form.thin T.form.second
        U.form.second,fun _ t => f.agrees (sub t)⟩
  have l := k.under B T.form lt (ht.between (fun _ t => mem_union.mpr (.inl t))
    (fun _ t => mem_union.mpr (.inl t)) sub)
  have r := k.under B U.form lu (hu.between (fun _ t => mem_union.mpr (.inr t))
    (fun _ t => mem_union.mpr (.inr t)) sub)
  refine ⟨_,k.sheet,fun y o => ⟨order_mid P.locked o l,order_mid P.locked o r,?_⟩⟩
  intro i x j t n z a b
  exact mem_union.mpr ((mem_union.mp (k.meet_point B o x t n a b)).imp
    (T.points i z) (U.points i z))
end IU1634.Internal
