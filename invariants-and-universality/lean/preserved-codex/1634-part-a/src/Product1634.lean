import ExactTransfer1631

/-!
The closed and ccc factors of M₃. A partition of the product is a
mixture, along a partition in the closed factor, of partitions in the
ccc factor. The latter partitions can thus be coded using §16.3.1.
-/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634
open Cardinal Order EastonGround IU1632
universe u v
variable {P Q K : Type u} [Preorder P] [Preorder Q]

private def pullEvent (f : P → Q) (hm : Monotone f)
    (hl : ∀ p q, q ≤ f p → ∃ r ≤ p, f r = q) (a : PosetRO Q) : PosetRO P :=
  ⟨⟨{p | f p ∈ roSet a}, fun _ _ h hp => a.val.lower (hm h) hp⟩, by
    ext p
    apply (lower_mem_double _ _).trans
    change regularize (fun r => f r ∈ roSet a) p ↔ f p ∈ roSet a
    constructor
    · intro h
      refine (regularize_roSet a _).mp fun q hq => ?_
      obtain ⟨r, hr, he⟩ := hl p q hq
      obtain ⟨s, hs, ha⟩ := h r hr
      exact ⟨f s, (hm hs).trans_eq he, ha⟩
    · exact fun h r hr => ⟨r, le_rfl, a.val.lower (hm hr) h⟩⟩

private theorem pullEvent_iSup (f : P → Q) (hm : Monotone f)
    (hl : ∀ p q, q ≤ f p → ∃ r ≤ p, f r = q) {I : Type v} (a : I → PosetRO Q) :
    pullEvent f hm hl (⨆ i, a i) = ⨆ i, pullEvent f hm hl (a i) := by
  apply le_antisymm
  · intro p hp
    refine (roSet_iSup_any _ _).mpr fun r hr => ?_
    obtain ⟨q, hq, i, ha⟩ := (roSet_iSup_any _ _).mp
      (show f p ∈ roSet (⨆ i, a i) from hp) (f r) (hm hr)
    obtain ⟨s, hs, he⟩ := hl r q hq
    exact ⟨s, hs, i, show f s ∈ roSet (a i) by rw [he]; exact ha⟩
  · exact iSup_le fun i p hp => (le_iSup a i : a i ≤ ⨆ j, a j) (a := f p) hp

private theorem pullEvent_iInf (f : P → Q) (hm : Monotone f)
    (hl : ∀ p q, q ≤ f p → ∃ r ≤ p, f r = q) {I : Type v} (a : I → PosetRO Q) :
    pullEvent f hm hl (⨅ i, a i) = ⨅ i, pullEvent f hm hl (a i) := by
  apply le_antisymm
  · exact le_iInf fun i p hp => (iInf_le a i : (⨅ j, a j) ≤ a i) (a := f p) hp
  · intro p hp
    refine (condition_le_iff (f p) _).mp (le_iInf fun i => (condition_le_iff _ _).mpr ?_)
    have h := (condition_le_iff p _).mpr hp
    exact (condition_le_iff p (pullEvent f hm hl (a i))).mp (h.trans (iInf_le _ i))

def leftLift (Q : Type u) [Preorder Q] (a : PosetRO P) : PosetRO (P × Q) :=
  pullEvent Prod.fst (fun _ _ h => h.1)
    (fun t p h => ⟨(p,t.2), ⟨h,le_rfl⟩, rfl⟩) a

def rightLift (P : Type u) [Preorder P] (b : PosetRO Q) : PosetRO (P × Q) :=
  pullEvent Prod.snd (fun _ _ h => h.2)
    (fun t q h => ⟨(t.1,q), ⟨le_rfl,h⟩, rfl⟩) b

theorem leftLift_mono (Q : Type u) [Preorder Q] : Monotone (leftLift (P := P) Q) :=
  fun _ _ h _ hp => h hp

theorem rightLift_mono (P : Type u) [Preorder P] : Monotone (rightLift (Q := Q) P) :=
  fun _ _ h _ hp => h hp

theorem leftLift_injective (Q : Type u) [Preorder Q] [Nonempty Q] :
    Function.Injective (leftLift (P := P) Q) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  intro a b e
  apply Heyting.Regular.coe_injective
  ext p
  exact show (p,q) ∈ roSet (leftLift Q a) ↔ (p,q) ∈ roSet (leftLift Q b) by rw [e]

theorem rightLift_injective (P : Type u) [Preorder P] [Nonempty P] :
    Function.Injective (rightLift (Q := Q) P) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  intro a b e
  apply Heyting.Regular.coe_injective
  ext q
  exact show (p,q) ∈ roSet (rightLift P a) ↔ (p,q) ∈ roSet (rightLift P b) by rw [e]

theorem leftLift_iSup (Q : Type u) [Preorder Q] {I : Type v} (a : I → PosetRO P) :
    leftLift Q (⨆ i, a i) = ⨆ i, leftLift Q (a i) := pullEvent_iSup _ _ _ _

theorem rightLift_iSup (P : Type u) [Preorder P] {I : Type v} (a : I → PosetRO Q) :
    rightLift P (⨆ i, a i) = ⨆ i, rightLift P (a i) := pullEvent_iSup _ _ _ _

theorem leftLift_iInf (Q : Type u) [Preorder Q] {I : Type v} (a : I → PosetRO P) :
    leftLift Q (⨅ i, a i) = ⨅ i, leftLift Q (a i) := pullEvent_iInf _ _ _ _

theorem rightLift_iInf (P : Type u) [Preorder P] {I : Type v} (a : I → PosetRO Q) :
    rightLift P (⨅ i, a i) = ⨅ i, rightLift P (a i) := pullEvent_iInf _ _ _ _

theorem leftLift_inf (Q : Type u) [Preorder Q] (a b : PosetRO P) :
    leftLift Q (a ⊓ b) = leftLift Q a ⊓ leftLift Q b := rfl

theorem rightLift_inf (P : Type u) [Preorder P] (a b : PosetRO Q) :
    rightLift P (a ⊓ b) = rightLift P a ⊓ rightLift P b := rfl

theorem leftLift_top (Q : Type u) [Preorder Q] :
    leftLift Q (⊤ : PosetRO P) = ⊤ := rfl

theorem rightLift_top (P : Type u) [Preorder P] :
    rightLift P (⊤ : PosetRO Q) = ⊤ := rfl

theorem leftLift_bot (Q : Type u) [Preorder Q] :
    leftLift Q (⊥ : PosetRO P) = ⊥ := rfl

theorem rightLift_bot (P : Type u) [Preorder P] :
    rightLift P (⊥ : PosetRO Q) = ⊥ := rfl

theorem leftLift_compl (Q : Type u) [Preorder Q] (a : PosetRO P) :
    leftLift Q aᶜ = (leftLift Q a)ᶜ := by
  apply Heyting.Regular.coe_injective
  ext ⟨p,q⟩
  change p ∈ (a.valᶜ : LowerSet P) ↔ (p,q) ∈ ((leftLift Q a).valᶜ : LowerSet (P × Q))
  rw [lower_mem_hnot, lower_mem_hnot]
  exact ⟨fun h t ht => h t.1 ht.1, fun h r hr => h (r,q) ⟨hr,le_rfl⟩⟩

theorem rightLift_compl (P : Type u) [Preorder P] (a : PosetRO Q) :
    rightLift P aᶜ = (rightLift P a)ᶜ := by
  apply Heyting.Regular.coe_injective
  ext ⟨p,q⟩
  change q ∈ (a.valᶜ : LowerSet Q) ↔ (p,q) ∈ ((rightLift P a).valᶜ : LowerSet (P × Q))
  rw [lower_mem_hnot, lower_mem_hnot]
  exact ⟨fun h t ht => h t.2 ht.2, fun h r hr => h (p,r) ⟨le_rfl,hr⟩⟩

def leftIndex (Q : Type u) [Preorder Q] (x : Index (PosetRO P) K) :
    Index (PosetRO (P × Q)) K where
  piece i := leftLift Q (x.piece i)
  total := by rw [← leftLift_iSup, x.total, leftLift_top]
  apart := fun _ _ h => disjoint_iff_inf_le.mpr (leftLift_mono Q (x.apart h).le_bot)

def rightIndex (P : Type u) [Preorder P] (x : Index (PosetRO Q) K) :
    Index (PosetRO (P × Q)) K where
  piece i := rightLift P (x.piece i)
  total := by rw [← rightLift_iSup, x.total, rightLift_top]
  apart := fun _ _ h => disjoint_iff_inf_le.mpr (rightLift_mono P (x.apart h).le_bot)

/-- Easton's argument for the ccc factor. If no extension of base
works, build an ω₁-sequence of pairwise incompatible conditions in Q.
At every stage only countably many earlier P conditions need a lower
bound. No bound on the size of Q is used. -/
theorem cccCapture [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (x : Index (PosetRO (P × Q)) K) (base : P) :
    ∃ p ≤ base, ∀ q : Q, ∃ r ≤ q, ∃ i, (p,r) ∈ roSet (x.piece i) := by
  classical
  let D (p : P) (q : Q) := ∃ i, (p,q) ∈ roSet (x.piece i)
  by_contra h
  have step (p : P) (hp : p ≤ base) :
      ∃ t : P × Q, t.1 ≤ p ∧ D t.1 t.2 ∧
        ∀ q : Q, D p q → ¬SparseNames.Compatible q t.2 := by
    obtain ⟨q, hq⟩ := not_forall.mp (fun h' => h ⟨p,hp,h'⟩)
    have ht : (p,q) ∈ roSet (⨆ i, x.piece i) := by rw [x.total]; exact roSet_top _
    obtain ⟨t, ht', hi⟩ := (roSet_iSup _ _).mp ht (p,q) le_rfl
    refine ⟨t, ht'.1, hi, ?_⟩
    rintro z ⟨i, hi⟩ ⟨r, hr, hr'⟩
    exact hq ⟨r, hr'.trans ht'.2, i,
      (x.piece i).val.lower (show (p,r) ≤ (p,z) from ⟨le_rfl,hr⟩) hi⟩
  let J := DeltaCount.Stage (succ (ℵ₀ : Cardinal.{u}))
  let spec (i : J) (g : ∀ j : J, j < i → P × Q) (t : P × Q) :=
    t.1 ≤ base ∧ D t.1 t.2 ∧ ∀ j (hj : j < i),
      t.1 ≤ (g j hj).1 ∧ ¬SparseNames.Compatible (g j hj).2 t.2
  let select (i : J) (g : ∀ j : J, j < i → P × Q) :=
    if hs : ∃ t, spec i g t then Classical.choose hs else (base,Classical.arbitrary Q)
  let f : J → P × Q := wellFounded_lt.fix select
  have inv (i : J) : spec i (fun j _ => f j) (f i) := by
    induction i using (wellFounded_lt (α := J)).induction with
    | h i ih =>
      let b (j : Set.Iio i) := (f j.val).1
      have hb : Antitone b := by
        intro j k hjk
        change j.val ≤ k.val at hjk
        rcases hjk.eq_or_lt with he | hl
        · exact le_of_eq (congrArg (fun z => (f z).1) he.symm)
        · exact ((ih k k.property).2.2 j hl).1
      obtain ⟨p, hp, hp'⟩ := lowerBound_below_wellOrder hP
        (DeltaCount.stage_initial_small i) b hb
        (fun j => (ih j j.property).1)
      obtain ⟨t, ht, hD, hn⟩ := step p hp
      have hs : ∃ t, spec i (fun j _ => f j) t := by
        refine ⟨t, ht.trans hp, hD, fun j hj =>
          ⟨ht.trans (hp' ⟨j,hj⟩), hn (f j).2 ?_⟩⟩
        obtain ⟨k, hk⟩ := (ih j hj).2.1
        exact ⟨k, (x.piece k).val.lower
          (show (p,(f j).2) ≤ f j from ⟨hp' ⟨j,hj⟩,le_rfl⟩) hk⟩
      have hfi : f i = select i (fun j _ => f j) := wellFounded_lt.fix_eq select i
      rw [hfi]
      simp only [select, dite_eq_left hs]
      exact hs.choose_spec
  obtain ⟨i,j,hij,hc⟩ := DeltaCount.stage_of_cc hQ (fun q => ⟨q,le_rfl,le_rfl⟩)
    (fun i => (f i).2)
  rcases hij.lt_or_gt with hlt | hlt
  · exact ((inv j).2.2 i hlt).2 hc
  · exact ((inv i).2.2 j hlt).2 (SparseNames.compatible_comm.mp hc)

/-- Fixing the first condition gives a regular open section in Q. -/
def sliceAt (p : P) (a : PosetRO (P × Q)) : PosetRO Q :=
  ⟨⟨{q | (p,q) ∈ roSet a}, fun _ _ h hq => a.val.lower
    (Prod.mk_le_mk.mpr ⟨le_rfl,h⟩) hq⟩, by
    ext q
    apply (lower_mem_double _ _).trans
    change regularize (fun r => (p,r) ∈ roSet a) q ↔ (p,q) ∈ roSet a
    constructor
    · intro h
      refine (regularize_roSet a _).mp fun t ht => ?_
      obtain ⟨s, hs, ha⟩ := h t.2 ht.2
      exact ⟨(t.1,s), ⟨le_rfl,hs⟩, a.val.lower
        (show (t.1,s) ≤ (p,s) from ⟨ht.1,le_rfl⟩) ha⟩
    · exact fun h r hr => ⟨r, le_rfl, a.val.lower
        (show (p,r) ≤ (p,q) from ⟨le_rfl,hr⟩) h⟩⟩

theorem sliceAt_le (p : P) (a : PosetRO (P × Q)) :
    leftLift Q (condition p) ⊓ rightLift P (sliceAt p a) ≤ a := by
  intro t ht
  have hp : t.1 ∈ roSet (condition p) := ht.1
  have hq : (p,t.2) ∈ roSet a := ht.2
  refine (regularize_roSet a t).mp fun r hr => ?_
  obtain ⟨s, hs, hs'⟩ := (lower_mem_double (principalDown P p) t.1).mp hp r.1 hr.1
  exact ⟨(s,r.2), ⟨hs,le_rfl⟩, a.val.lower
    (show (s,r.2) ≤ (p,t.2) from ⟨hs',hr.2⟩) hq⟩

theorem productLocal [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (x : Index (PosetRO (P × Q)) K) (base : P) :
    ∃ p ≤ base, ∃ a : Index (PosetRO Q) K,
      ∀ i, leftLift Q (condition p) ⊓ rightLift P (a.piece i) ≤ x.piece i := by
  obtain ⟨p,hp,h⟩ := cccCapture hP hQ x base
  let a : Index (PosetRO Q) K := {
    piece := fun i => sliceAt p (x.piece i)
    total := by
      apply eq_top_of_all_roSet
      exact fun q => (roSet_iSup _ q).mpr (fun r _ => h r)
    apart := by
      intro i j ne
      refine disjoint_iff_inf_le.mpr ?_
      intro q hq
      exact (roSet_bot (p,q) ((x.apart ne).le_bot
        (show (p,q) ∈ roSet (x.piece i ⊓ x.piece j) from ⟨hq.1,hq.2⟩))).elim
  }
  exact ⟨p,hp,a,fun i => sliceAt_le p (x.piece i)⟩

/-- A name for one color in the full product gives a P-name for
a Q-partition. Each selected Q-partition computes the original value
on its entire P-piece. -/
theorem splitProduct [Nonempty P] [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (x : Index (PosetRO (P × Q)) K) :
    ∃ ξ : Index (PosetRO P) (Index (PosetRO Q) K),
      ∀ a i, leftLift Q (ξ.piece a) ⊓ rightLift P (a.piece i) ≤ x.piece i := by
  let good (a : Index (PosetRO Q) K) (p : P) :=
    ∀ i, leftLift Q (condition p) ⊓ rightLift P (a.piece i) ≤ x.piece i
  let v (a : Index (PosetRO Q) K) := ⨆ p : {p // good a p}, condition p.val
  have hv : (⊤ : PosetRO P) ≤ ⨆ a, v a := by
    refine le_of_positive_dense fun p _ => ?_
    obtain ⟨r,hr,a,ha⟩ := productLocal hP hQ x p
    exact ⟨r,hr,(condition_le_iff _ _).mp (le_iSup_of_le a
      (le_iSup_of_le (⟨r,ha⟩ : {t // good a t}) le_rfl))⟩
  obtain ⟨_,_,a,_⟩ := productLocal hP hQ x (Classical.arbitrary P)
  have : Nonempty (Index (PosetRO Q) K) := ⟨a⟩
  obtain ⟨ξ,hξ⟩ := Index.select v hv
  refine ⟨ξ, fun b i => ?_⟩
  have hb : ξ.piece b ≤ v b := by simpa only [top_inf_eq] using hξ b
  apply (inf_le_inf_right _ (leftLift_mono Q hb)).trans
  unfold v
  rw [leftLift_iSup, iSup_inf_eq]
  exact iSup_le fun p => p.property i

/-- Mixing the selected partitions recovers the original partition
exactly, including all zero-valued cells. -/
theorem splitProduct_mix [Nonempty P] [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (x : Index (PosetRO (P × Q)) K) :
    ∃ ξ : Index (PosetRO P) (Index (PosetRO Q) K),
      (leftIndex Q ξ).mix (rightIndex P) = x := by
  obtain ⟨ξ,hξ⟩ := splitProduct hP hQ x
  exact ⟨ξ, IU1631.partition_rigid (fun i => iSup_le fun a => hξ a i)⟩

end IU1634
end
