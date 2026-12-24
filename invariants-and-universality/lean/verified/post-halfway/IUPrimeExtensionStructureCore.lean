import IUPrimeExtensionBorelRanks

open Set Function MeasureTheory Ordinal Order
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

abbrev RelationalCoordinate := Σ n : ℕ,ℕ × (Fin n→ℕ)
abbrev StructureTape := Bits RelationalCoordinate
abbrev NatTuple (k : ℕ) := Fin k→ℕ

def appendNat {k : ℕ} (a : NatTuple k) (t : ℕ) : NatTuple (k+1) :=
  Fin.lastCases t a

@[simp] theorem appendNat_castSucc {k : ℕ} (a : NatTuple k) (t : ℕ) (i : Fin k) :
    appendNat a t i.castSucc = a i := by simp [appendNat]

@[simp] theorem appendNat_last {k : ℕ} (a : NatTuple k) (t : ℕ) :
    appendNat a t (Fin.last k) = t := by simp [appendNat]

def structureIso (M N : StructureTape) : Prop :=
  ∃ e : ℕ ≃ ℕ,∀ n i (u : NatTuple n),M ⟨n,i,u⟩ = N ⟨n,i,e∘u⟩

theorem structureIso_equivalence : Equivalence structureIso := by
  constructor
  · intro M
    exact ⟨Equiv.refl _,fun _ _ _=>rfl⟩
  · rintro M N ⟨e,he⟩
    refine ⟨e.symm,fun n i u=>?_⟩
    have eq : (e ∘ e.symm ∘ u) = u := by funext k; simp
    calc
      N ⟨n,i,u⟩ = N ⟨n,i,e ∘ (e.symm ∘ u)⟩ := congrArg (fun w : NatTuple n=>N ⟨n,i,w⟩) eq.symm
      _ = M ⟨n,i,e.symm∘u⟩ := (he n i (e.symm∘u)).symm
  · rintro M N P ⟨e,he⟩ ⟨d,hd⟩
    exact ⟨e.trans d,fun n i u=>(he n i u).trans (hd n i (e∘u))⟩

def atomAgree {k : ℕ} (M : StructureTape) (u : NatTuple k)
    (N : StructureTape) (v : NatTuple k) : Prop :=
  (∀ i j,u i=u j ↔ v i=v j) ∧
    ∀ (n i : ℕ) (s : Fin n→Fin k),M ⟨n,i,u∘s⟩=N ⟨n,i,v∘s⟩

def backForth (a : Ordinal.{0}) {k : ℕ} (M : StructureTape) (u : NatTuple k)
    (N : StructureTape) (v : NatTuple k) : Prop :=
  atomAgree M u N v ∧ ∀ b : Ordinal.{0},b<a →
    (∀ x : ℕ,∃ y : ℕ,backForth b M (appendNat u x) N (appendNat v y)) ∧
    (∀ y : ℕ,∃ x : ℕ,backForth b M (appendNat u x) N (appendNat v y))
termination_by a
decreasing_by all_goals assumption

theorem backForth_mono {a b : Ordinal.{0}} {k : ℕ} {M N : StructureTape} {u v : NatTuple k}
    (h : backForth b M u N v) (le : a≤b) : backForth a M u N v := by
  rw [backForth] at h ⊢
  exact ⟨h.1,fun d l=>h.2 d (l.trans_le le)⟩

theorem backForth_atom {a : Ordinal.{0}} {k : ℕ} {M N : StructureTape} {u v : NatTuple k}
    (h : backForth a M u N v) : atomAgree M u N v := by
  rw [backForth] at h
  exact h.1

theorem backForth_step {a : Ordinal.{0}} {k : ℕ} {M N : StructureTape} {u v : NatTuple k}
    (h : backForth (Order.succ a) M u N v) :
    (∀ x : ℕ,∃ y : ℕ,backForth a M (appendNat u x) N (appendNat v y)) ∧
    (∀ y : ℕ,∃ x : ℕ,backForth a M (appendNat u x) N (appendNat v y)) := by
  rw [backForth] at h
  exact h.2 a (Order.lt_succ a)

theorem backForth_symm (a : Ordinal.{0}) {k : ℕ} {M N : StructureTape} {u v : NatTuple k}
    (h : backForth a M u N v) : backForth a N v M u := by
  revert k M N u v
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro k M N u v h
    rw [backForth] at h ⊢
    refine ⟨⟨fun i j=>(h.1.1 i j).symm,fun n i s=>(h.1.2 n i s).symm⟩,?_⟩
    intro b hb
    exact ⟨fun x=>let ⟨y,r⟩ := (h.2 b hb).2 x; ⟨y,ih b hb r⟩,
      fun y=>let ⟨x,r⟩ := (h.2 b hb).1 y; ⟨x,ih b hb r⟩⟩

theorem backForth_trans (a : Ordinal.{0}) {k : ℕ} {M N P : StructureTape} {u v w : NatTuple k}
    (h : backForth a M u N v) (g : backForth a N v P w) : backForth a M u P w := by
  revert k M N P u v w
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro k M N P u v w h g
    rw [backForth] at h g ⊢
    refine ⟨⟨fun i j=>(h.1.1 i j).trans (g.1.1 i j),fun n i s=>(h.1.2 n i s).trans
      (g.1.2 n i s)⟩,?_⟩
    intro b hb
    constructor
    · intro x
      obtain ⟨y,hy⟩ := (h.2 b hb).1 x
      obtain ⟨z,hz⟩ := (g.2 b hb).1 y
      exact ⟨z,ih b hb hy hz⟩
    · intro z
      obtain ⟨y,hy⟩ := (g.2 b hb).2 z
      obtain ⟨x,hx⟩ := (h.2 b hb).2 y
      exact ⟨x,ih b hb hx hy⟩

theorem backForth_iso (a : Ordinal.{0}) {M N : StructureTape} (e : ℕ ≃ ℕ)
    (he : ∀ n i (u : NatTuple n),M ⟨n,i,u⟩ = N ⟨n,i,e∘u⟩)
    {k : ℕ} (u : NatTuple k) : backForth a M u N (e∘u) := by
  revert k
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro k u
    rw [backForth]
    refine ⟨⟨fun _ _=>e.injective.eq_iff.symm,fun n i s=>he n i (u∘s)⟩,?_⟩
    intro b hb
    have ex (x : ℕ) : e∘appendNat u x = appendNat (e∘u) (e x) := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simp
      · simp
    constructor
    · intro x
      refine ⟨e x,?_⟩
      rw [← ex]
      exact ih b hb (appendNat u x)
    · intro y
      refine ⟨e.symm y,?_⟩
      rw [← show e∘appendNat u (e.symm y) = appendNat (e∘u) y by simp [ex]]
      exact ih b hb (appendNat u (e.symm y))

theorem backForth_refl (a : Ordinal.{0}) (M : StructureTape) {k : ℕ} (u : NatTuple k) :
    backForth a M u M u :=
  backForth_iso a (Equiv.refl _) (fun _ _ _=>rfl) u

theorem atomAgree_borel {k : ℕ} (u v : NatTuple k) :
    MeasurableSet {p : StructureTape×StructureTape | atomAgree p.1 u p.2 v} := by
  have hr (n i : ℕ) (t : Fin n→Fin k) :
      Measurable (fun p : StructureTape×StructureTape=> p.1 ⟨n,i,u∘t⟩ = p.2 ⟨n,i,v∘t⟩) :=
    ((measurable_pi_apply (⟨n,i,u∘t⟩ : RelationalCoordinate)).comp measurable_fst).eq
      ((measurable_pi_apply (⟨n,i,v∘t⟩ : RelationalCoordinate)).comp measurable_snd)
  exact (measurable_const.and (Measurable.forall fun n=>Measurable.forall fun i=>
    Measurable.forall (hr n i))).setOf

theorem backForth_borel (a : Ordinal.{0}) (ha : a<ω₁) {k : ℕ} (u v : NatTuple k) :
    MeasurableSet {p : StructureTape×StructureTape | backForth a p.1 u p.2 v} := by
  revert k
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro k u v
    let : Countable (Iio a) := (Cardinal.countable_Iio_of_lt_omega_one ha).to_subtype
    have meas : ∀ (b : Iio a) (x y : ℕ),
        Measurable (fun p : StructureTape×StructureTape =>
          backForth b.val p.1 (appendNat u x) p.2 (appendNat v y)) :=
      fun b x y=> measurableSet_setOfPred.1
        (ih b.val b.property (b.property.trans ha) (appendNat u x) (appendNat v y))
    have h : {p : StructureTape×StructureTape | backForth a p.1 u p.2 v} =
      {p | atomAgree p.1 u p.2 v ∧ ∀ b : Iio a,
        (∀ x : ℕ, ∃ y : ℕ,backForth b.val p.1 (appendNat u x) p.2 (appendNat v y)) ∧
        (∀ y : ℕ, ∃ x : ℕ,backForth b.val p.1 (appendNat u x) p.2 (appendNat v y))} := by
      ext p
      rw [mem_ofPred_eq,mem_ofPred_eq,backForth]
      exact and_congr_right (fun _=>⟨fun h b=>h b.val b.property,fun h b hb=>h ⟨b,hb⟩⟩)
    rw [h]
    exact ((measurableSet_setOfPred.1 (atomAgree_borel u v)).and
      (Measurable.forall fun b : Iio a=>
        (Measurable.forall fun x=>Measurable.exists (meas b x)).and
        (Measurable.forall fun y=>Measurable.exists (fun x=>meas b x y)))).setOf

end InvariantsUniversality.PrimeExtension
