import IU11121RowsUniversalCode
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

open IU16410.CohenRealization
namespace UniversalCode

abbrev UT := ∀ M : ZFCModel.{0}, (ℕ → M.obj) → M.obj
def UTerm (t : UT) :=
  ∀ d i : ℕ, UniversalCode (fun M s => s i = t M (fun j => s (j+d)))

theorem successor (i j : ℕ) : UniversalCode (fun M s => s i = M.succ (s j)) := by
  have e : UniversalCode (fun M s => ∀ x, M.mem x (s i) ↔ M.mem x (s j) ∨ x = s j) := by
    univBase11121
  exact e.congr fun M _ s => ⟨fun h => M.laws.ext _ _ fun x => (h x).trans
    (M.mem_succ _ _).symm,fun h x => by rw [h,M.mem_succ]⟩

theorem index (j : ℕ) : UTerm (fun _ s => s j) := fun d i => equal i (j+d)
theorem nil : UTerm (fun M _ => M.empty) := by
  intro _ i
  have k : UniversalCode (fun M s => ∀ z, ¬M.mem z (s i)) := by univBase11121
  exact k.congr fun M _ _ => ⟨fun h => M.laws.ext _ _ fun x =>
    iff_of_false (h x) (M.laws.empty_spec x),fun h => h.symm ▸ M.laws.empty_spec⟩

theorem ind (i : ℕ) : UniversalCode (fun M s => M.inductiveSet (s i)) := by
  have k : UniversalCode (fun M s => (∃ z, (∀ x, ¬M.mem x z) ∧ M.mem z (s i)) ∧
      ∀ x y, M.mem x (s i) → y = M.succ x → M.mem y (s i)) := by
    repeat' first | apply successor | apply UniversalCode.both | apply UniversalCode.every |
      apply UniversalCode.neg | apply UniversalCode.imp | apply UniversalCode.some |
      apply UniversalCode.atom
  apply k.congr
  intro M _ s
  constructor
  · rintro ⟨⟨a,ha,ma⟩,step⟩
    have e := M.laws.ext a M.empty fun z => iff_of_false (ha z) (M.laws.empty_spec z)
    exact ⟨e ▸ ma,fun x hx => step x _ hx rfl⟩
  · exact fun h => ⟨⟨_,M.laws.empty_spec,h.1⟩,fun x _ hx e => e.symm ▸ h.2 x hx⟩

theorem om : UTerm (fun M _ => M.omega) := by
  intro _ i
  have h : UniversalCode (fun M s => M.inductiveSet (s i) ∧ ∀ z, M.inductiveSet z → M.sub (s i) z) :=
    (ind i).both (UniversalCode.every ((ind 0).imp (subset (i+1) 0)))
  exact h.congr fun M _ _ => ⟨fun k => M.laws.ext _ _ fun z =>
    ⟨k.2 _ M.laws.infinity.1 z,M.laws.infinity.2 _ k.1 z⟩,fun e => e.symm ▸ M.laws.infinity⟩

variable {t0 t1 t2 : UT}
theorem ap (h0 : UTerm t0) (h1 : UTerm t1) :
    UTerm (fun M s => M.app (t0 M s) (t1 M s)) := by
  intro d i
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M (fun j => s (j+d)) ∧
      ∃ x1, x1 = t1 M (fun j => s (j+d)) ∧
      s i = M.app x0 x1) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 (d+1) 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 (d+2) 0)
    exact app (i+2) 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem opair (h0 : UTerm t0) (h1 : UTerm t1) :
    UTerm (fun M s => M.ordered (t0 M s) (t1 M s)) := by
  intro d i
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M (fun j => s (j+d)) ∧
      ∃ x1, x1 = t1 M (fun j => s (j+d)) ∧
      s i = M.ordered x0 x1) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 (d+1) 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 (d+2) 0)
    exact pair (i+2) 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem inc (h0 : UTerm t0) :
    UTerm (fun M s => M.succ (t0 M s)) := by
  intro d i
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M (fun j => s (j+d)) ∧
      s i = M.succ x0) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 (d+1) 0)
    exact successor (i+1) 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]


theorem natCode (n : ℕ) : UTerm (fun M _ => numeral M.toSets n) := by
  induction n with
  | zero => exact nil
  | succ n ih => exact inc ih
theorem oneCode : UTerm (fun M _ => M.one) := inc nil
theorem twoCode : UTerm (fun M _ => M.two) := inc oneCode
theorem width (d : Measured.Kind) (h : UTerm t0) (k : UTerm t1) :
    UTerm (fun M s => arity M.toSets d (t0 M s) (t1 M s)) := by
  cases d
  · exact ap h k
  · exact oneCode
theorem kindEq (d e : Measured.Kind) : UniversalCode (fun _ _ => d = e) := by
  by_cases h : d = e
  · exact (equal 0 0).congr fun _ _ _ => iff_of_true rfl h
  · exact (equal 0 0).neg.congr fun _ _ _ => iff_of_false (fun b => b rfl) h

end UniversalCode

end
end IU11121.Spectra.FreshRows
