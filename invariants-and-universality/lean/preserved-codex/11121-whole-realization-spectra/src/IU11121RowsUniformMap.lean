import IU11121RowsUniformTerms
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
variable {t0 t1 t2 : UT}

theorem memT (h0 : UTerm t0) (h1 : UTerm t1) :
    UniversalCode (fun M s => M.mem (t0 M s) (t1 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      M.mem x0 x1) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    exact atom 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem eqT (h0 : UTerm t0) (h1 : UTerm t1) :
    UniversalCode (fun M s => (t0 M s) = (t1 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      x0 = x1) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    exact equal 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem subT (h0 : UTerm t0) (h1 : UTerm t1) :
    UniversalCode (fun M s => M.sub (t0 M s) (t1 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      M.sub x0 x1) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    exact subset 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem entryT (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => M.atPair (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      M.atPair x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact entry 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

macro "univTerms11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.atom |
    apply UniversalCode.equal |
    apply UniversalCode.entry |
    apply UniversalCode.pair |
    apply UniversalCode.subset |
    apply UniversalCode.app |
    apply UniversalCode.successor |
    apply UniversalCode.kindEq |
    apply UniversalCode.both |
    apply UniversalCode.either |
    apply UniversalCode.iff |
    apply UniversalCode.neg |
    apply UniversalCode.imp |
    apply UniversalCode.some |
    apply UniversalCode.every |
    apply UniversalCode.index |
    apply UniversalCode.nil |
    apply UniversalCode.om |
    apply UniversalCode.oneCode |
    apply UniversalCode.twoCode |
    apply UniversalCode.natCode |
    apply UniversalCode.ap |
    apply UniversalCode.opair |
    apply UniversalCode.inc |
    apply UniversalCode.width |
    apply UniversalCode.memT |
    apply UniversalCode.eqT |
    apply UniversalCode.entryT |
    apply UniversalCode.subT)

theorem mapping (i j k : ℕ) : UniversalCode (fun M s => M.Map (s i) (s j) (s k)) := by
  unfold Sets.Map
  univTerms11121
theorem injection (i j : ℕ) : UniversalCode (fun M s => M.InjOn (s i) (s j)) := by
  unfold Sets.InjOn
  univTerms11121
theorem ontoMap (i j k : ℕ) : UniversalCode (fun M s => M.Onto (s i) (s j) (s k)) := by
  unfold Sets.Onto
  univTerms11121
theorem leCard (i j : ℕ) : UniversalCode (fun M s => M.AtMost (s i) (s j)) :=
  UniversalCode.some ((mapping 0 (i+1) (j+1)).both (injection 0 (i+1)))
theorem eqCard (i j : ℕ) : UniversalCode (fun M s => M.Equinum (s i) (s j)) :=
  UniversalCode.some ((mapping 0 (i+1) (j+1)).both
    ((injection 0 (i+1)).both (ontoMap 0 (i+1) (j+1))))
theorem mapT (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => M.Map (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      M.Map x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact mapping 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem leCardT (h0 : UTerm t0) (h1 : UTerm t1) :
    UniversalCode (fun M s => M.AtMost (t0 M s) (t1 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      M.AtMost x0 x1) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    exact leCard 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem eqCardT (h0 : UTerm t0) (h1 : UTerm t1) :
    UniversalCode (fun M s => M.Equinum (t0 M s) (t1 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      M.Equinum x0 x1) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    exact eqCard 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]


end UniversalCode

end
end IU11121.Spectra.FreshRows
