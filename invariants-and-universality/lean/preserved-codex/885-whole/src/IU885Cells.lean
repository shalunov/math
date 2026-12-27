import IU885JointSeries

/-! The actual cells of earlier output words, as sets of input tapes.
Every such cell is one of the prefix events in the bank at the next stage. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {R B F I C g i m n A Y r x y U : M}

def Origin (R i r A : M) := ∀ x, x ∈ₘ A ↔ Tape x ∧ ∀ j, j ∈ₘ i →
  (j ∈ₘ r ↔ ∃ B, edge R j B ∧ x ∈ₘ B)

theorem origin (R i r : M) : ∃ A, Origin R i r A := by
  obtain ⟨A,h⟩ := separation (power ωₘ) (fun x =>
    ∀ j, j ∈ₘ i → (j ∈ₘ r ↔ ∃ B, edge R j B ∧ x ∈ₘ B)) (by iu884_formula)
  exact ⟨A,fun _ => (h _).trans (and_congr power_spec Iff.rfl)⟩

theorem Origin.unique (a : Origin R i r A) (b : Origin R i r B) : A = B :=
  ZF.ext fun x => (a x).trans (b x).symm

theorem Origin.start (a : Origin R ∅ₘ r A) : A = power ωₘ :=
  ZF.ext fun x => (a x).trans ⟨fun e => power_spec.mpr e.1,fun h =>
    ⟨power_spec.mp h,fun j e => (zero j e).elim⟩⟩

theorem Origin.step (b : BlockSequence R) (a : Origin R i r A) (w : Origin R (succ i) r Y)
    (e : edge R i B) : ∃ Z, Side B (i ∈ₘ r) Z ∧ Restricts A Z Y := by
  obtain ⟨Z,u,d⟩ : ∃ Z, Side B (i ∈ₘ r) Z ∧
      ∀ x, Tape x → (x ∈ₘ Z ↔ (i ∈ₘ r ↔ x ∈ₘ B)) := by
    by_cases h : i ∈ₘ r
    · exact ⟨B,.inl ⟨h,rfl⟩,fun _ _ => ⟨fun l => ⟨fun _ => l,fun _ => h⟩,fun e => e.mp h⟩⟩
    obtain ⟨Z,v⟩ := (IU851.Join.host (model M)).hasDiff (power ωₘ) B
    refine ⟨Z,.inr ⟨h,v⟩,fun x t => ?_⟩
    exact (v x).trans ((and_iff_right (power_spec.mpr t)).trans (by
      change ¬ x ∈ₘ B ↔ (i ∈ₘ r ↔ x ∈ₘ B)
      tauto))
  refine ⟨Z,u,fun x => ?_⟩
  have eq : (∃ D, edge R i D ∧ x ∈ₘ D) ↔ x ∈ₘ B :=
    ⟨fun ⟨_,g,l⟩ => b.1.2.2 _ _ _ g e ▸ l,fun l => ⟨B,e,l⟩⟩
  rw [w,a]
  constructor
  · rintro ⟨t,l⟩
    exact ⟨⟨t,fun j k => l j ((mem_succ _ _).mpr (.inl k))⟩,
      (d x t).mpr ((l i (successor_mem i)).trans eq)⟩
  · rintro ⟨⟨t,l⟩,z⟩
    refine ⟨t,fun j k => ?_⟩
    rcases (mem_succ _ _).mp k with h|rfl
    · exact l _ h
    · exact ((d _ t).mp z).trans eq.symm

theorem Prefix.refine {bit : Prop} {Z : M} (h : Prefix m A) (s : Sub m n)
    (b : Span m n U B) (t : Side B bit Z) (l : Restricts A Z Y) : Prefix n Y := by
  refine ⟨fun _ v => h.1 _ ((l _).mp v).1,?_⟩
  intro x y v ty eq
  obtain ⟨a,z⟩ := (l _).mp v
  have tx := h.1 _ a
  have q : x ∈ₘ B ↔ y ∈ₘ B := by
    rw [b,b]
    exact ⟨fun ⟨_,u,w,c⟩ => ⟨ty,u,w,fun j k r => (c _ k r).trans (eq _ k)⟩,
      fun ⟨_,u,w,c⟩ => ⟨tx,u,w,fun j k r => (c _ k r).trans (eq _ k).symm⟩⟩
  refine (l _).mpr ⟨h.2 _ _ a ty (fun j e => eq j (s _ e)),?_⟩
  rcases t with ⟨_,rfl⟩|⟨_,g⟩
  · exact q.mp z
  · exact (g _).mpr ⟨power_spec.mpr ty,fun e => ((g _).mp z).2 (q.mpr e)⟩

theorem JointSeries.prefix (v : JointSeries C g F R) (t : edge F i m)
    (h : Origin R i r A) : Prefix m A := by
  let P := fun i => ∀ m r A, edge F i m → Origin R i r A → Prefix m A
  suffices z : ∀ i, i ∈ₘ ωₘ → P i from z i (v.1.val t).1 m r A t h
  refine omega_induction P (by iu884_formula) ?_ ?_
  · intro m r A _ h'
    rw [h'.start]
    exact ⟨fun _ j => power_spec.mp j,fun _ _ _ l _ => power_spec.mpr l⟩
  intro i k ih n r Y f b
  obtain ⟨B,e⟩ := v.2.2.1.1.2.1 i k
  obtain ⟨m,n',j,w,_,l,_,_,s⟩ := v.2.2.2 i B e
  obtain rfl := v.1.2.2 _ _ _ w f
  obtain ⟨A,a⟩ := origin R i r
  obtain ⟨Z,u,d⟩ := a.step v.2.2.1 b e
  exact (ih _ _ _ j a).refine (nat_trans _ (v.1.val f).2 _ l) s u d

theorem cell_partition (i R : M) (k : i ∈ₘ ωₘ) :
    ∃ P, MapOn P (power i) (power (power ωₘ)) ∧
      (∀ r A, edge P r A ↔ r ∈ₘ power i ∧ Origin R i r A) ∧
      (∀ x, Tape x → ∃! r, ∃ A, edge P r A ∧ x ∈ₘ A) ∧ KFin (power i) := by
  obtain ⟨P,h,t⟩ := graph_of (a:=power i) (b:=power (power ωₘ)) (Origin R i)
    (by iu884_formula) (by
      intro r _
      obtain ⟨A,b⟩ := origin R i r
      exact ⟨A,power_spec.mpr (fun _ j => power_spec.mpr ((b _).mp j).1),b⟩)
    (fun _ _ _ _ e f => e.unique f)
  refine ⟨P,h,t,?_,(k_nat _ k).power⟩
  intro x tx
  obtain ⟨r,g⟩ := separation i (fun j => ∃ B, edge R j B ∧ x ∈ₘ B) (by iu884_formula)
  obtain ⟨A,b⟩ := origin R i r
  have u : r ∈ₘ power i := power_spec.mpr (fun _ e => ((g _).mp e).1)
  refine ⟨r,⟨A,(t _ _).mpr ⟨u,b⟩,(b _).mpr ⟨tx,
    fun j k => (g _).trans (and_iff_right k)⟩⟩,?_⟩
  rintro z ⟨Y,l,w⟩
  obtain ⟨v,a⟩ := (t _ _).mp l
  have eq := ((a _).mp w).2
  exact ZF.ext fun j => (show j ∈ₘ z ↔ j ∈ₘ i ∧ ∃ B, edge R j B ∧ x ∈ₘ B from
    ⟨fun e => ⟨power_spec.mp v _ e,(eq _ (power_spec.mp v _ e)).mp e⟩,
      fun e => (eq _ e.1).mpr e.2⟩).trans (g j).symm

