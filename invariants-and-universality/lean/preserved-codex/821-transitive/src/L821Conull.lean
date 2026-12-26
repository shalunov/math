import L821Residual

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

theorem full_cover (z : ZFModel M) (ad : AD M) {R : Z} (r : R ∈ M)
    (tot : Total M R) {f : ℕ → Piece M} (h : IFun z f) (near : ∀ n, Near R n (f n)) :
    fairHaar (⋂ i, omitSet (f i)) = 0 := by
  by_contra bad
  obtain ⟨A,ha,pos,sub⟩ := closed_residual h.app1 bad
  obtain ⟨c,hc,mc,dom⟩ := positive_piece z ad r tot ha pos
  obtain ⟨n,small⟩ := ENNReal.exists_inv_two_pow_lt mc
  have dis : Disjoint (onSet c) (onSet (f n)) := by
    apply internal_disjoint z
    exact fun x hx m t => t (sub _ (dom x hx m) n)
  obtain ⟨d,hd,e⟩ := merge_piece z hc (near n).1 dis
  have ds : Disjoint (omitSet d) (onSet c) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have a : x ∈ onSet d := e.symm ▸ Or.inl hy
    exact a hx
  have su : omitSet d ∪ onSet c ⊆ omitSet (f n) := by
    intro x hx
    apply not_not.mp
    intro hx'
    rcases hx with t|t
    · have g : x ∈ onSet d := e.symm ▸ Or.inr hx'
      exact g t
    · exact Set.disjoint_left.mp dis t hx'
  have l := (measure_mono (μ:=fairHaar) su).trans (near_bound (near n) hd)
  rw [measure_union ds (on_closed c).measurableSet] at l
  exact small.not_ge (ENNReal.le_of_add_le_add_left (measure_ne_top fairHaar _) l)

def finiteBasis (B : ℕ → Marked M Word) (k : ℕ) : Basis :=
  fun w => ∀ i < k, reaches (B i).val w

theorem finite_open (B : ℕ → Marked M Word) (k : ℕ) (x : Tape) :
    x ∈ basicOpen (finiteBasis B k) ↔ ∀ i < k, x ∈ basicOpen (B i).val := by
  constructor
  · rintro ⟨w,h,t⟩ i l
    exact reaches_at (h i l) t
  · intro h
    have e (i : Fin k) : ∃ w, (B i).val w ∧ x ∈ rawCylinder w := h _ i.isLt
    choose w hw c using e
    let n := Finset.univ.sup (fun i : Fin k => (w i).length)
    refine ⟨tapePrefix x n,fun i l => ⟨_,hw ⟨i,l⟩,head_prefix (c ⟨i,l⟩) ?_⟩,
      prefix_self_in_rawCylinder x n⟩
    exact Finset.le_sup (f:=fun i : Fin k => (w i).length) (Finset.mem_univ _)

theorem finite_resident {B : ℕ → Marked M Word} (a : IFun z B) :
    IPred z (fun t : ℕ × Word => finiteBasis B t.1 t.2) := by
  let i := IFun.snd z (ℕ × Word) ℕ
  let k := (IFun.fst z ℕ Word).up ℕ
  let w := (IFun.snd z ℕ Word).up ℕ
  exact ((i.lt k).imp ((a.comp i).reaches w)).all

theorem small_cover {B : ℕ → Marked M Word} (a : IFun z B)
    (h : fairHaar (⋂ i, basicOpen (B i).val) = 0) :
    ∃ E : ℕ → Set Tape, openSequence M E ∧ (∀ n, fairHaar (E n) ≤ tiny n) ∧
      (⋂ i, basicOpen (B i).val) ⊆ ⋂ n, E n := by
  let U := fun k => basicOpen (finiteBasis B k)
  have anti : Antitone U := by
    intro k l e x hx
    exact (finite_open _ _ _).mpr fun i r => (finite_open _ _ _).mp hx i (r.trans_le e)
  have eq : (⋂ k, U k) = ⋂ i, basicOpen (B i).val := by
    ext x
    simp only [Set.mem_iInter,U,finite_open]
    exact ⟨fun r i => r (i+1) i (Nat.lt_succ_self i),fun r _ i _ => r i⟩
  have m := anti.measure_iInter (μ:=fairHaar)
    (fun i => (basis_open (finiteBasis B i)).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩
  rw [eq,h] at m
  have q := finite_resident a
  let n := IFun.fst z ℕ ℕ
  let k := IFun.snd z ℕ ℕ
  have r : IPred z (fun p : ℕ × ℕ => fairHaar (U p.2) ≤ tiny p.1) :=
    (q.collect.comp k).tinyTest n
  have ex (i : ℕ) : ∃ j, fairHaar (U j) ≤ tiny i := by
    obtain ⟨j,l⟩ := iInf_lt_iff.mp (m.symm.trans_lt (tiny_pos i))
    exact ⟨j,l.le⟩
  obtain ⟨s,hs,sm⟩ := r.select ex
  refine ⟨fun i => U (s i),?_,sm,?_⟩
  · exact IPred.toOpen (B:=fun i => finiteBasis B (s i))
      (q.pull ((hs.up Word).zip (IFun.snd z ℕ Word)))
  · rw [← eq]
    exact fun _ hx => Set.mem_iInter.mpr fun i => Set.mem_iInter.mp hx (s i)

end IU821Internal

