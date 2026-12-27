import IU885Trace
/-! Detect the complement of the finite-change saturation by finite tests.
Compactness is an internal finite bank of possible replacement prefixes. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {A B C D m n i j x y z F E : M} {a : Amount M}

def Fails (A m n x : M) := Sub m n ∧ ∀ y, y ∈ₘ A →
  ¬(∀ i, i ∈ₘ n → ¬i ∈ₘ m → (i ∈ₘ x ↔ i ∈ₘ y))

def Absent (A m n D : M) := ∀ r, r ∈ₘ D ↔ Sub r n ∧ Fails A m n r

theorem absent (A m n : M) : ∃ D, Absent A m n D := by
  obtain ⟨D,d⟩ := separation (power n) (Fails A m n) (by iu884_formula)
  exact ⟨D,fun _ => (d _).trans (and_congr power_spec Iff.rfl)⟩

omit [ZF M] in
theorem Fails.up (h : Fails A m n x) (s : Sub n i) : Fails A m i x :=
  ⟨sub_trans h.1 s,fun y t f => h.2 y t (fun k e => f k (s k e))⟩

theorem fail_cap : Fails A m n (cap x n) ↔ Fails A m n x := by
  refine and_congr_right (fun _ => ?_)
  constructor
  · exact fun h y hy e => h y hy (fun i k w =>
      ((mem_cap _ _ _).trans (and_iff_left k)).trans (e i k w))
  exact fun h y hy e => h y hy (fun i k w =>
    ((mem_cap _ _ _).trans (and_iff_left k)).symm.trans (e i k w))

def Miss (A m n B : M) := ∀ x, x ∈ₘ B ↔ Tape x ∧ Fails A m n x

theorem Miss.band (h : Miss A m n B) (u : Absent A m n D) : Band n D B := by
  intro x
  rw [h]
  apply and_congr_right
  intro _
  constructor
  · exact fun f => ⟨cap x n,(u _).mpr ⟨fun _ e => ((mem_cap _ _ _).mp e).2,
      fail_cap.mpr f⟩,mem_cap _ _⟩
  rintro ⟨r,g,l⟩
  obtain rfl : r = cap x n := ZF.ext fun i => (l i).trans (mem_cap _ _ i).symm
  exact fail_cap.mp ((u _).mp g).2

theorem miss (A m n : M) : ∃ B, Miss A m n B := by
  obtain ⟨B,d⟩ := separation (power ωₘ) (Fails A m n) (by iu884_formula)
  exact ⟨B,fun _ => (d _).trans (and_congr power_spec Iff.rfl)⟩

def Outside (A m B : M) := ∀ x, x ∈ₘ B ↔ Tape x ∧ ∃ n, n ∈ₘ ωₘ ∧ Fails A m n x

theorem outside (A m : M) : ∃ B, Outside A m B := by
  obtain ⟨B,d⟩ := separation (power ωₘ) (fun x => ∃ n, n ∈ₘ ωₘ ∧ Fails A m n x)
    (by iu884_formula)
  exact ⟨B,fun _ => (d _).trans (and_congr power_spec Iff.rfl)⟩

theorem no_tail (s : Solid A a) (k : m ∈ₘ ωₘ) (t : Tape x)
    (h : ∀ y, y ∈ₘ A → ¬Tail x y m) : ∃ n, n ∈ₘ ωₘ ∧ Fails A m n x := by
  let P := fun D => ∃ n, n ∈ₘ ωₘ ∧ Sub m n ∧ ∀ r, r ∈ₘ D → ∀ y,
    Splice m r x y → ∀ z, z ∈ₘ A → ¬Agree n z y
  have c : P (power m) := by
    refine kfin_ind (k_nat _ k).power P (by iu884_formula)
      ⟨m,k,sub_self _,fun _ j => (zero _ j).elim⟩ ?_
    rintro D r U _ _ e ⟨n,b,l,d⟩
    obtain ⟨y,v,w⟩ := splice t k r
    have ne : ¬y ∈ₘ A := fun i => h _ i (fun _ _ o => (w.outside o).symm)
    obtain ⟨j,u,q⟩ := s.2.2.1 _ v ne
    obtain ⟨p,i,ln,lj⟩ := common_bound b u
    refine ⟨p,i,sub_trans l ln,?_⟩
    intro r' g y' w' z z' a'
    rcases (e _).mp g with f|rfl
    · exact d _ f _ w' _ z' (a'.mono ln)
    obtain rfl := w.unique w'
    exact q _ z' (a'.mono lj)
  obtain ⟨n,b,l,d⟩ := c
  refine ⟨n,b,l,?_⟩
  intro z z' f
  obtain ⟨y,_,w⟩ := splice t k (cap z m)
  refine d (cap z m) (power_spec.mpr (fun _ j => ((mem_cap _ _ _).mp j).2)) _ w _ z' ?_
  intro i u
  by_cases e : i ∈ₘ m
  · exact (((w.inside e).trans (mem_cap _ _ _)).trans (and_iff_left e)).symm
  exact (f i u e).symm.trans (w.outside e).symm

def Saturated (A C : M) := ∀ x, x ∈ₘ C ↔ Tape x ∧ ∃ y, y ∈ₘ A ∧ EZero x y

theorem saturated (A : M) : ∃ C, Saturated A C := by
  obtain ⟨C,d⟩ := separation (power ωₘ) (fun x => ∃ y, y ∈ₘ A ∧ EZero x y)
    (by iu884_formula)
  exact ⟨C,fun _ => (d _).trans (and_congr power_spec Iff.rfl)⟩

