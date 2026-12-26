import L821Choice

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

open MeasureTheory
open InvariantsUniversality.Chapter4.Eggleston

theorem basic_stages (B : Basis) : basicOpen B = ⋃ n, stageOpen B n := by
  ext x
  constructor
  · rintro ⟨w,b,h⟩
    exact Set.mem_iUnion.mpr ⟨w.length,(stage_iff B _ x).mpr
      ⟨w,b,head_prefix h le_rfl⟩⟩
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    obtain ⟨w,b,p⟩ := (stage_iff B _ x).mp hn
    exact ⟨w,b,tail_prefix_forces_cylinder p (prefix_self_in_rawCylinder x n)⟩

theorem mono_stages (B : Basis) : Monotone (stageOpen B) := by
  intro n m le x h
  obtain ⟨w,b,p⟩ := (stage_iff B _ x).mp h
  exact (stage_iff B _ x).mpr ⟨w,b,p.trans (tapePrefix_isPrefix x le)⟩

def cost (n k : ℕ) : ℝ≥0∞ := k / (2:ℝ≥0∞)^n

theorem cost_iff (B : Basis) (n k : ℕ) :
    fairHaar (basicOpen B) ≤ cost n k ↔
      ∀ j, (wordsAt B j).card * 2^n ≤ k * 2^j := by
  rw [basic_stages,(mono_stages B).measure_iUnion,iSup_le_iff]
  apply forall_congr'
  intro j
  rw [stage_mass,cost,ENNReal.div_le_iff (by simp) (by simp),
    div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  norm_cast

theorem IFun.costTest {B : X → Marked M Word} {n k : X → ℕ}
    (a : IFun z B) (b : IFun z n) (c : IFun z k) :
    IPred z (fun x => fairHaar (basicOpen (B x).val) ≤ cost (n x) (k x)) := by
  let j := IFun.snd z X ℕ
  let w := IFun.snd z (X × ℕ) Word
  have d := IFun.stageCount (B:=fun p : X × ℕ => (B p.1).val)
    (((a.up ℕ).up Word).mark w) j
  exact (((d.mul (b.pow2.up ℕ)).le ((c.up ℕ).mul j.pow2)).all).congr
    fun x => (cost_iff (B x).val (n x) (k x)).symm

theorem IFun.tinyTest {B : X → Marked M Word} {n : X → ℕ}
    (a : IFun z B) (b : IFun z n) :
    IPred z (fun x => fairHaar (basicOpen (B x).val) ≤ tiny (n x)) :=
  (a.costTest b (IFun.const z X (1:ℕ))).congr fun _ => by
    simp [cost,tiny,one_div,ENNReal.inv_pow]

def Near (R : Z) (n : ℕ) (c : Piece M) :=
  Works R c ∧ ∀ d : Piece M, Works R d → ∀ k, fairHaar (omitSet d) ≤ cost n k →
    fairHaar (omitSet c) ≤ cost n k

theorem near_internal (z : ZFModel M) {R : Z} (r : R ∈ M) :
    IPred z (fun p : ℕ × Piece M => Near R p.1 p.2) := by
  let n := IFun.fst z ℕ (Piece M)
  let c := IFun.snd z ℕ (Piece M)
  let d := IFun.snd z (ℕ × Piece M) (Piece M)
  let k := IFun.snd z ((ℕ × Piece M) × Piece M) ℕ
  let b := (n.up (Piece M)).up ℕ
  have t := (((d.app1.up ℕ).costTest b k).imp (((c.app1.up (Piece M)).up ℕ).costTest b k)).all
  exact ((works_internal z r).pull c).and ((((works_internal z r).pull d).imp t).all)

theorem unit_cost (n : ℕ) : cost n (2^n) = 1 := by
  unfold cost
  push_cast
  exact ENNReal.div_self (by simp) (by simp)

theorem exists_near (z : ZFModel M) {R : Z} (n : ℕ) : ∃ c : Piece M, Near R n c := by
  classical
  let P := fun k => ∃ c : Piece M, Works R c ∧ fairHaar (omitSet c) ≤ cost n k
  have ex : ∃ k, P k := by
    have u : IPred z (fun _ : Word => True) :=
      ((IFun.id z Word).equal (IFun.id z Word)).congr fun _ => by simp
    have v : IPred z (fun _ : ℕ × Word => False) :=
      ((IFun.id z (ℕ × Word)).equal (IFun.id z _)).not.congr fun _ => by simp
    let c : Piece M := (⟨_,u.mem⟩,⟨_,v.mem⟩)
    refine ⟨2^n,c,?_,by rw [unit_cost]; exact prob_le_one⟩
    intro x h
    exact (h ⟨[],trivial,by simp⟩).elim
  obtain ⟨c,w,m⟩ := Nat.find_spec ex
  refine ⟨c,w,fun d h k l => m.trans ?_⟩
  have m₁ : Nat.find ex ≤ k := Nat.find_min' ex ⟨d,h,l⟩
  unfold cost
  exact ENNReal.div_le_div_right (by exact_mod_cast m₁) _

theorem near_bound {R : Z} {n : ℕ} {c d : Piece M} (a : Near R n c) (b : Works R d) :
    fairHaar (omitSet c) ≤ fairHaar (omitSet d) + tiny n := by
  classical
  have ex : ∃ k, fairHaar (omitSet d) ≤ cost n k :=
    ⟨2^n,by rw [unit_cost]; exact prob_le_one⟩
  refine (a.2 d b _ (Nat.find_spec ex)).trans ?_
  cases e : Nat.find ex with
  | zero => simp [cost]
  | succ k =>
    have l : cost n k < fairHaar (omitSet d) :=
      lt_of_not_ge (Nat.find_min ex (e.symm ▸ Nat.lt_succ_self k))
    have add : cost n (k+1) = cost n k + tiny n := by
      simp [cost,tiny,ENNReal.add_div,one_div,ENNReal.inv_pow]
    rw [add]
    exact add_le_add_left l.le _

theorem best_pieces (z : ZFModel M) (ad : AD M) {R : Z} (r : R ∈ M) :
    ∃ f : ℕ → Piece M, IFun z f ∧ ∀ n, Near R n (f n) :=
  piece_sequence z ad (near_internal z r) (exists_near z)

end IU821Internal

