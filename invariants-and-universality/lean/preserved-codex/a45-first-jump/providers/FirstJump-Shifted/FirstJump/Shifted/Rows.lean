import FirstJump.Shifted.Common
import FirstJump.Shifted.Adjoin

/-! The quantifiers over programs and over all minima, with level zero
representing the paper's first test level. -/

open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape rawCylinder)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 1400
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open)

open FirstJump.Minima (RandomMinimum)

def rowOpen (a : ℕ) (x : Tape) (n : ℕ) := Prod.mk x ⁻¹' actualTestLevel a n

theorem row_open (a n : ℕ) : IsOpen (actualTestLevel a n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x,y⟩ ⟨i,w,v,u⟩
  obtain ⟨t,h,r⟩ := (records_exact _ _ _ _).mpr v
  refine ⟨PiNat.cylinder x t ×ˢ rawCylinder w,?_,
    (PiNat.isOpen_cylinder (fun _ => Bool) _ _).prod (rawCylinder_open w),
    PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl),u⟩
  rintro ⟨x',y'⟩ ⟨hx,hy⟩
  exact ⟨i,w,(records_exact _ _ _ _).mp
    ⟨t,valid_transfer h (fun l hl => congrArg Bool.toNat (PiNat.mem_cylinder_iff.mp hx l hl).symm),r⟩,hy⟩

theorem encodeRows {x : Tape} {g : ℕ →. ℕ} (h : Nat.RecursiveIn (tapeOracle x) g) :
    ∃ a, ∀ n, oracleEnumeratedLevel g n = rowOpen a x n := by
  obtain ⟨a,e⟩ := (tape_evaluator_exact _ _).mp h
  refine ⟨a,fun n => Set.ext fun t => ?_⟩
  simp only [rowOpen,actualTestLevel,Set.mem_preimage,oracleEnumeratedLevel,Set.mem_ofPred_eq,e]

theorem row_mono {x y : Tape} (h : ActualTuringLe x y) (a : ℕ) :
    ∃ b, ∀ n, rowOpen a x n = rowOpen b y n := by
  obtain ⟨b,e⟩ := encodeRows (recursive_oracle_mono h (tape_denotation x (exprAt a)).1)
  exact ⟨b,fun n => (actualTestLevel_section_exact x a n).trans (e n)⟩

def Rows (a j : ℕ) (A B m : Tape) :=
  ∀ n, m ∈ rowOpen a A n ∧ fairHaar (rowOpen a A n \ rowOpen j B n) = 0 ∧
    fairHaar (rowOpen j B n) ≤ fairTestBudget n

def HasTests (A B m : Tape) := ∃ a j, Rows a j A B m

theorem HasTests.mono {A B A' B' m : Tape} (q : HasTests A B m)
    (a : ActualTuringLe A A') (b : ActualTuringLe B B') : HasTests A' B' m := by
  obtain ⟨e,j,g⟩ := q
  obtain ⟨e',u⟩ := row_mono a e
  obtain ⟨j',v⟩ := row_mono b j
  refine ⟨e',j',fun n => ?_⟩
  rw [← u, ← v]
  exact g n

theorem HasTests.not_le {x A B m : Tape} (q : HasTests A B m) (u : MartinLofRelative x m) :
    ¬ ActualTuringLe A x := by
  rintro h
  obtain ⟨a,j,v⟩ := q
  obtain ⟨k,hk⟩ := u _ (recursive_oracle_mono h (tape_denotation A (exprAt a)).1)
    (fun n => by
      rw [← actualTestLevel_section_exact]
      refine (measure_mono_ae ?_).trans (v n).2.2
      apply ae_iff.mpr
      refine measure_mono_null (t:=rowOpen a A n \ rowOpen j B n) ?_ (v n).2.1
      intro t d
      exact ⟨not_not.mp (fun b => d (fun q => (b q).elim)), fun b => d (fun _ => b)⟩)
  rw [← actualTestLevel_section_exact] at hk
  exact hk (v k).1

theorem rows_borel {α : Type} [MeasurableSpace α] {A B m : α → Tape}
    (a j : ℕ) (hA : Measurable A) (hB : Measurable B) (hm : Measurable m) :
    MeasurableSet {x | Rows a j (A x) (B x) (m x)} := by
  simp only [Rows,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  let S : Set (α × Tape) := {z | (A z.1,z.2) ∈ actualTestLevel a n}
  let T : Set (α × Tape) := {z | (B z.1,z.2) ∈ actualTestLevel j n}
  have s : MeasurableSet S := (actualTestLevel_borel a n).preimage
    ((hA.comp measurable_fst).prodMk measurable_snd)
  have t : MeasurableSet T := (actualTestLevel_borel j n).preimage
    ((hB.comp measurable_fst).prodMk measurable_snd)
  have v (x) : rowOpen a (A x) n \ rowOpen j (B x) n = Prod.mk x ⁻¹' (S \ T) := by ext; rfl
  have w (x) : rowOpen j (B x) n = Prod.mk x ⁻¹' T := by ext; rfl
  have h : MeasurableSet {x | m x ∈ rowOpen a (A x) n} :=
    (actualTestLevel_borel a n).preimage (hA.prodMk hm)
  simp only [v]
  simp only [w]
  exact h.inter ((measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=fairHaar) (s.diff t))
    measurable_const).inter (measurableSet_le (measurable_measure_prodMk_left (ν:=fairHaar) t)
      measurable_const))

theorem tests_borel {α : Type} [MeasurableSpace α] {A B m : α → Tape}
    (hA : Measurable A) (hB : Measurable B) (hm : Measurable m) :
    MeasurableSet {x | HasTests (A x) (B x) (m x)} := by
  simp only [HasTests,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun j => rows_borel a j hA hB hm

theorem minimum_index (x m : Tape) : RandomMinimum x m ↔ MartinLofRelative x m ∧
    ∃ e, Least (rowOpen e x 0)ᶜ m := by
  constructor
  · rintro ⟨r,S,⟨g,hg,w⟩,v,u⟩
    obtain ⟨e,z⟩ := encodeRows hg
    have d := congrArg (fun A : Set Tape => Aᶜ) (w.trans (z 0))
    simp only [compl_compl] at d
    exact ⟨r,e,by rw [← d]; exact ⟨v,fun t ht => (lex_iff _ _).mpr (u t ht)⟩⟩
  rintro ⟨r,e,v⟩
  refine ⟨r,_,⟨_,(tape_denotation x (exprAt e)).1,?_⟩,v.1,fun t ht =>
    (lex_iff _ _).mp (v.2 t ht)⟩
  rw [compl_compl,← actualTestLevel_section_exact]
  rfl

theorem minimum_countable (x : Tape) : {m | RandomMinimum x m}.Countable := by
  have one (e) : {m | Least (rowOpen e x 0)ᶜ m}.Subsingleton := fun _ a _ b => Least.unique a b
  exact (Set.countable_iUnion fun e => (one e).countable).mono fun m h =>
    mem_iUnion.mpr ((minimum_index x m).mp h).2

theorem randomMinimum_borel : MeasurableSet {z : Tape × Tape | RandomMinimum z.1 z.2} := by
  simp only [minimum_index]
  apply MeasurableSet.inter martinLofRelative_borel
  change MeasurableSet {z : Tape × Tape | ∃ e, Least (rowOpen e z.1 0)ᶜ z.2}
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun e =>
    least_graph (S:=fun x => (rowOpen e x 0)ᶜ) (row_open e 0).isClosed_compl

theorem randomMinimum_congr {x y m : Tape} (h : RandomMinimum x m)
    (e : actualDegree x = actualDegree y) : RandomMinimum y m := by
  obtain ⟨r,S,hS,v⟩ := h
  obtain ⟨a,b⟩ := (actualDegree_eq_iff _ _).mp e
  exact ⟨fun f hf => r f (recursive_oracle_mono b hf),S,hS.mono a,v⟩

/-- Post-transfer tests with the jump already replaced by its presentation
from the minimum. The theorem about the jump is used before this interface. -/
def EveryMinimum (f : Tape → Tape) (x : Tape) :=
  ∀ m, RandomMinimum x m → HasTests (f x) (join (x,m)) m

theorem everyMinimum_invariant {f} (hi : Invariant f) {x y : Tape}
    (e : actualDegree x = actualDegree y) (h : EveryMinimum f x) : EveryMinimum f y :=
  fun m u => (h m (randomMinimum_congr u e.symm)).mono ((actualDegree_eq_iff _ _).mp (hi x y e)).1
    (join_mono ((actualDegree_eq_iff _ _).mp e).1 (ActualTuringLe.refl _))

theorem everyMinimum_borel {f} (hf : Measurable f) : MeasurableSet {x | EveryMinimum f x} := by
  let G := {p : Tape × Tape | RandomMinimum p.1 p.2 ∧ ¬ HasTests (f p.1) (join p) p.2}
  have m : MeasurableSet G := randomMinimum_borel.inter
    (tests_borel (hf.comp measurable_fst) join_continuous.measurable measurable_snd).compl
  have c (x) : {y | (x,y) ∈ G}.Countable := (minimum_countable x).mono fun _ h => h.1
  obtain ⟨A,u,i,_,v⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections m c
  have e : {x | EveryMinimum f x} = (Prod.fst '' G)ᶜ := by
    ext x
    constructor
    · rintro h ⟨⟨x,y⟩,⟨r,q⟩,rfl⟩
      exact q (h _ r)
    exact fun h y r => by_contra fun q => h ⟨(x,y),⟨r,q⟩,rfl⟩
  rw [e,← v,Set.image_iUnion]
  exact (MeasurableSet.iUnion fun n => (u n).image_of_measurable_injOn measurable_fst (i n)).compl

theorem everyMinimum_strict {f} (h : Cone (EveryMinimum f))
    (low : Cone (fun x => ActualTuringLe x (f x))) : Cone (fun x => Strict x (f x)) := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,q⟩ := low
  obtain ⟨c,u,v⟩ := tape_cones_meet a b
  refine ⟨c,fun x hx => ⟨q _ (ActualTuringLe.trans v hx),?_⟩⟩
  obtain ⟨m,r⟩ := Minima.exists_randomMinimum x
  exact (p x (ActualTuringLe.trans u hx) m r).not_le r.1

end
end FirstJump.Shifted
