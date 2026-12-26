import IU821Generic

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

open InvariantsUniversality.Chapter8.LocalSelection

/-- A banned cylinder already witnessed by a finite history. -/
def Already (M t w : Z) : Prop :=
  ∀ j ∈ numbers, ∀ b ∈ numbers, pair j b ∈ w →
    ∃ k ∈ numbers, pair j k ∈ t ∧ (High M k ↔ b = nat 1)

def Safe (M B t : Z) :=
  ∀ i ∈ numbers, ∀ w ∈ M, pair i w ∈ B → ¬Already M t w

theorem safe_mono (B : Z) (t u : Z) (sub : t ⊆ u) (h : Safe M B u) : Safe M B t := by
  intro i hi w hw e a
  apply h _ hi _ hw e
  intro j hj b hb c
  obtain ⟨k,hk,r,m⟩ := a j hj b hb c
  exact ⟨k,hk,sub r,m⟩

theorem alreadyFormula (z : ZFModel M) {C : Context M} {T W : C.Space → Z}
    (t : C.Reads T) (w : C.Reads W) (N : C.Reads (fun _ => numbers))
    (o : C.Reads (fun _ => nat 0)) (u : C.Reads (fun _ => nat 1)) :
    C.Expresses (fun a => Already M (T a) (W a)) := by
  unfold Already
  apply ball z N
  apply ball z N.lift
  apply Expresses.imp ((C.here.lift.opair C.more.here z).mem w.lift.lift)
  apply bex z N.lift.lift
  exact ((C.here.lift.lift.opair C.more.more.here z).mem t.lift.lift.lift).conj
    ((highFormula z C.more.more.here N.lift.lift.lift o.lift.lift.lift u.lift.lift.lift).iff
    (C.more.here.lift.eq u.lift.lift.lift))

theorem safeFormula (z : ZFModel M) {C : Context M} {B T : C.Space → Z}
    (b : C.Reads B) (t : C.Reads T) (N : C.Reads (fun _ => numbers))
    (o : C.Reads (fun _ => nat 0)) (u : C.Reads (fun _ => nat 1)) :
    C.Expresses (fun a => Safe M (B a) (T a)) := by
  unfold Safe
  apply ball z N
  apply allIn
  exact ((C.here.lift.opair C.more.here z).mem b.lift.lift).imp
    (alreadyFormula z t.lift.lift C.more.here N.lift.lift o.lift.lift u.lift.lift).neg

theorem already_read (z : ZFModel M) {p : ℕ → ℕ} {w : Z} {n : ℕ}
    (h : Already M (listCode (before p n)) w) : Matches w (real (readTape p)) := by
  intro j hj b hb a
  obtain ⟨i,rfl⟩ := mem_range.mp hj
  obtain ⟨k,hk,r,m⟩ := h _ (nat_mem_numbers i) _ hb a
  obtain ⟨k,rfl⟩ := mem_range.mp hk
  rw [high_iff z,← (before_digit.mp r).2] at m
  rwa [mem_real,readTape,beq_iff_eq]

theorem read_already (z : ZFModel M) {p : ℕ → ℕ} {w : Word}
    (h : readTape p ∈ rawCylinder w) :
    Already M (listCode (before p w.length)) (listCode (w.map Bool.toNat)) := by
  intro j hj b hb a
  obtain ⟨i,rfl⟩ := mem_range.mp hj
  obtain ⟨v,rfl⟩ := mem_range.mp hb
  have l : i < w.length := by simpa using (digit_mem.mp a).choose
  have m := (matches_iff _ _).mpr h _ (nat_mem_numbers i) _ (nat_mem_numbers v) a
  rw [mem_real,readTape,beq_iff_eq] at m
  exact ⟨_,nat_mem_numbers (p i),before_digit.mpr ⟨l,rfl⟩,(high_iff z _).trans m⟩

theorem reflect_avoidance (z : ZFModel M) {U : ℕ → Set Tape} (hU : openSequence M U)
    {x : Tape} (h : ∀ n, x ∉ U n) : ∃ y, realIn M y ∧ ∀ n, y ∉ U n := by
  obtain ⟨B,hB,eq⟩ := hU
  let p := fun j => Nat.pair (x j).toNat 0
  have eqx : readTape p = x := by
    funext i
    simp only [readTape,p,Nat.unpair_pair]
    cases x i <;> rfl
  let v := [opensCode B,numbers,nat 0,nat 1]
  have hv : ∀ a ∈ v, a ∈ M := by simp [v,hB,z.infinity,z.nat_mem]
  have f : (root M v).more.Expresses (fun a => Safe M (opensCode B) a.1.val) :=
    safeFormula z (param (v:=v) hB 0 (by simp [v]) rfl).lift (here _)
      (param (v:=v) z.infinity 1 (by simp [v]) rfl).lift
      (param (v:=v) (z.nat_mem 0) 2 (by simp [v]) rfl).lift
      (param (v:=v) (z.nat_mem 1) 3 (by simp [v]) rfl).lift
  have path (n : ℕ) : Safe M (opensCode B) (listCode (before p n)) := by
    intro i hi w hw e a
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    apply h i
    rw [eq,← eqx]
    exact (openAt_iff z _ _ _).mp ⟨w,hw,e,already_read z a⟩
  obtain ⟨q,hq,c⟩ := reflect_history z v hv (Safe M (opensCode B)) f (safe_mono _) path
  refine ⟨_,readTape_mem z hq,fun i m => ?_⟩
  rw [eq] at m
  obtain ⟨w,b,r⟩ := m
  exact c w.length _ (nat_mem_numbers i) _ (listCode_mem z (w.map Bool.toNat))
    (mem_range.mpr ⟨⟨(i,w),b⟩,rfl⟩) (read_already z r)

theorem internal_avoids_small_union (z : ZFModel M) {U : ℕ → Set Tape} (hU : openSequence M U)
    (small : fairHaar (⋃ n, U n) < 1) : ∃ y, realIn M y ∧ ∀ n, y ∉ U n := by
  by_cases a : ∀ x : Tape, ∃ n, x ∈ U n
  · have e : (⋃ n, U n) = Set.univ := Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (a x))
    simp [e] at small
  · push Not at a
    obtain ⟨x,h⟩ := a
    exact reflect_avoidance z hU h

end IU821Internal

