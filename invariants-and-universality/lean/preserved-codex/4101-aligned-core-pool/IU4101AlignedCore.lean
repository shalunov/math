import IU4101LookupPoolAlignment
import IU4101BottomBoard

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101FiniteBasis
open IU4101BottomBoard IU4101LookupPoolAlignment IU311Internal Classical
noncomputable section
namespace IU4101AlignedCore
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem aligned_in_pool {P x : M.obj} (h : InPool M (Aligned P) x) : InPool M P x := by
  obtain ⟨j,y,hy,hx⟩ := h
  rw [(aligned_reads P).2 j] at hx
  exact ⟨sourceLabel P j,y,hy,hx⟩

theorem aligned_good_sections {d Q P : M.obj} (h : RawGoodSections M d Q P) :
    RawGoodSections M d Q (Aligned P) :=
  fun a x s ad ax ap inj j => h a x s ad ax (fun i ia => aligned_in_pool (ap i ia)) inj j

/-- On the actual original signed carrier, the recatalogued pools indexed by
    physical finite cylinders retain all injected finite board sections of
    every transported Core test, and exact physical passage on good boards. -/
theorem actual_aligned_core_pool (P : RawPlan M) {C B z G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G) (core : IU4101.Core M.omega P.X B D) :
    ∃ Q P₀ K, Tests M M.omega M.empty Q ∧ Raw M (Aligned P₀) K ∧
      (∀ m : N M, PoolLocated (Aligned P₀) (lo m) m) ∧
      RawGoodSections M M.omega Q (Aligned P₀) ∧
      ∀ b, goodBoard G b → (Pass M Q b ↔ M.mem (physicalBoard P.a z c b) D) := by
  obtain ⟨Q,s,K,P₀,f,test,pool,sections,pass⟩ :=
    actual_pool_on_physical_core P basis za zv chart dense core
  obtain ⟨raw,located⟩ := aligned_raw pool.raw
  exact ⟨Q,P₀,K,test,raw,located,aligned_good_sections sections,pass⟩

private theorem restrict_array {d b x : M.obj} (bsub : M.sub b d) (hx : ArrayOn M d x) :
    ArrayOn M b (fixSlots M b x) := by
  have ht := tab_spec b ((V.const x).rd (V.root M))
  exact ⟨ht.1,fun i ib => (ht.2 i ib).symm ▸ hx.2 i (bsub i ib)⟩

/-- One actual dense extension with all already placed model-ω slots fixed,
    preserving the whole requested finite product cylinder. The prototype
    may contain arbitrary values at unplaced slots, including the residual
    coordinate. Already placed values need only agree on the specified bits. -/
theorem extends_on_test {d Q P a x y t : M.obj} (sections : RawGoodSections M d Q P)
    (sa : Small M a) (ad : M.sub a d) (xx : ArrayOn M a x)
    (values : ∀ i, M.mem i a → InPool M P (read M x i))
    (inj : Injects M a x) (yy : ArrayOn M d y)
    (st : Small M t) (td : M.sub t d) (n j : N M)
    (agrees : ∀ i, M.mem i t → M.mem i a → ∀ k : N M, k < n →
      (M.mem k.v (read M y i) ↔ M.mem k.v (read M x i))) :
    ∃ p, ArrayOn M d p ∧ (∀ i, M.mem i a → read M p i = read M x i) ∧
      cylinder M t n y p ∧ M.mem p (read M Q j.v) := by
  let b := finiteComplement M d a
  have split : Split M d a b := complement_splits ad
  have yh := restrict_array split.right yy
  obtain ⟨t₀,st₀,tb,cover⟩ := cyl_piece st b
  obtain ⟨w,hw,cy,hit⟩ := (sections a x sa ad xx values inj j).2 (fixSlots M b y)
    ⟨yh,empty_sub _⟩ t₀ st₀ tb n
  let p := glue M d a x w
  have pp : ArrayOn M d p := (split.fits xx hw.1).1
  have gets (i : M.obj) (hi : M.mem i d) := (glue_spec d a x w).2 i hi
  refine ⟨p,pp,fun i ia => (gets i (ad i ia)).trans (ite_eq_left ia),?_,
    (tail_iff hw.1 d a x _).mp hit⟩
  intro i it k kn
  by_cases ia : M.mem i a
  · rw [gets i (td i it),ite_eq_left ia]
    exact agrees i it ia k kn
  · have ib := ((split.1 i).mp (td i it)).resolve_left ia
    have e := cy i (cover i it ib) k kn
    rw [IU311Internal.read_fixed b y i ib] at e
    rw [gets i (td i it),ite_eq_right ia]
    exact e

/-- The actual finite stage yields a new open neighborhood certifying the
    hit: every later board in that neighborhood stays in the same test.
    The partial assignment is not assumed to have passed the remaining tests. -/
theorem extends_and_certifies {d Q P a x y t : M.obj} (tests : Tests M d M.empty Q)
    (sections : RawGoodSections M d Q P) (sa : Small M a) (ad : M.sub a d)
    (xx : ArrayOn M a x) (values : ∀ i, M.mem i a → InPool M P (read M x i))
    (inj : Injects M a x) (yy : ArrayOn M d y)
    (st : Small M t) (td : M.sub t d) (n j : N M)
    (agrees : ∀ i, M.mem i t → M.mem i a → ∀ k : N M, k < n →
      (M.mem k.v (read M y i) ↔ M.mem k.v (read M x i))) :
    ∃ p s, ArrayOn M d p ∧ (∀ i, M.mem i a → read M p i = read M x i) ∧
      cylinder M t n y p ∧ M.mem p (read M Q j.v) ∧ Small M s ∧ M.sub s d ∧
      ∃ m : N M, ∀ q, ArrayOn M d q → cylinder M s m p q → M.mem q (read M Q j.v) := by
  obtain ⟨p,pp,pins,ppcy,hit⟩ :=
    extends_on_test sections sa ad xx values inj yy st td n j agrees
  obtain ⟨s,ss,sd,m,keep⟩ := (tests.2 j).1 p ⟨pp,empty_sub _⟩ hit
  exact ⟨p,s,pp,pins,ppcy,hit,ss,sd,m,fun q qq => keep q ⟨qq,empty_sub _⟩⟩
end IU4101AlignedCore
