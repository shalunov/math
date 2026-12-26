import L821Optimize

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

theorem IPred.select {P : X × ℕ → Prop} (a : IPred z P) (ex : ∀ x, ∃ n, P (x,n)) :
    ∃ f : X → ℕ, IFun z f ∧ ∀ x, P (x,f x) := by
  classical
  exact ⟨_,IFun.least a ex ((IFun.fst z ℕ ℕ).lt (IFun.snd z ℕ ℕ)),fun x => Nat.find_spec (ex x)⟩

def misses (B : Basis) (n : ℕ) : Basis := fun w => w.length = n ∧ ¬reaches B w

theorem misses_eq (B : Basis) (n : ℕ) : basicOpen (misses B n) = (stageOpen B n)ᶜ := by
  ext x
  rw [Set.mem_compl_iff,stage_iff]
  constructor
  · rintro ⟨w,⟨e,h⟩,m⟩ v
    change tapePrefix x w.length = w at m
    rw [e] at m
    exact h (m ▸ v)
  · intro h
    exact ⟨tapePrefix x n,⟨prefix_length x n,h⟩,prefix_self_in_rawCylinder x n⟩

theorem IFun.missesCode {B : X → Marked M Word} {n : X → ℕ}
    (a : IFun z B) (b : IFun z n) :
    ∃ f : X → Marked M Word, IFun z f ∧ ∀ x, (f x).val = misses (B x).val (n x) := by
  let w := IFun.snd z X Word
  have p := (w.wlen.equal (b.up Word)).and ((a.up Word).reaches w).not
  exact ⟨_,p.collect,fun _ => rfl⟩

theorem IFun.capCode {B D : X → Marked M Word} (a : IFun z B) (b : IFun z D) :
    ∃ f : X → Marked M Word, IFun z f ∧
      ∀ x, basicOpen (f x).val = basicOpen (B x).val ∩ basicOpen (D x).val := by
  let w := IFun.snd z X Word
  have p := ((a.up Word).reaches w).and ((b.up Word).reaches w)
  exact ⟨_,p.collect,fun x => cap_open (B x).val (D x).val⟩

theorem stage_loss {B : Basis} {δ : ℝ≥0∞} (d : 0 < δ) :
    ∃ n, fairHaar (basicOpen B \ stageOpen B n) ≤ δ := by
  have anti : Antitone (fun n => basicOpen B \ stageOpen B n) := by
    intro i j h x u
    exact ⟨u.1,fun m => u.2 (mono_stages B h m)⟩
  have eq : (⋂ n, basicOpen B \ stageOpen B n) = ∅ := by
    rw [← Set.sdiff_iUnion,← basic_stages,Set.sdiff_self]
  have m (n : ℕ) : MeasurableSet (stageOpen B n) :=
    (show IsClosed (stageOpen B n) from isClosed_biUnion_finset fun _ _ =>
      rawCylinder_closed _).measurableSet
  have e := anti.measure_iInter (μ:=fairHaar)
    (fun i => ((basis_open B).measurableSet.diff (m i)).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩
  rw [eq,measure_empty] at e
  obtain ⟨i,r⟩ := iInf_lt_iff.mp (e.symm.trans_lt d)
  exact ⟨i,r.le⟩

theorem stage_loss_test {B : ℕ → Marked M Word} (a : IFun z B) (k : ℕ) :
    IPred z (fun p : ℕ × ℕ =>
      fairHaar (basicOpen (B p.1).val \ stageOpen (B p.1).val p.2) ≤ tiny (k+(p.1+1))) := by
  let i := IFun.fst z ℕ ℕ
  let n := IFun.snd z ℕ ℕ
  obtain ⟨D,hD,eD⟩ := (a.up ℕ).missesCode n
  obtain ⟨F,hF,eF⟩ := (a.up ℕ).capCode hD
  let j := (IFun.const z (ℕ × ℕ) k).add (i.add (IFun.const z _ (1:ℕ)))
  refine (hF.tinyTest j).congr ?_
  rintro ⟨l,t⟩
  have eq : basicOpen (F (l,t)).val = basicOpen (B l).val \ stageOpen (B l).val t := by
    rw [eF,eD,misses_eq,Set.sdiff_eq]
  rw [eq]

theorem internal_stages {B : ℕ → Marked M Word} (a : IFun z B) (k : ℕ) :
    ∃ f : ℕ → ℕ, IFun z f ∧
      ∀ i, fairHaar (basicOpen (B i).val \ stageOpen (B i).val (f i)) ≤ tiny (k+(i+1)) := by
  have q (i : ℕ) : ∃ n, fairHaar (basicOpen (B i).val \ stageOpen (B i).val n) ≤ tiny (k+(i+1)) :=
    stage_loss (B:=(B i).val) (tiny_pos (k+(i+1)))
  exact (stage_loss_test a k).select q

theorem open_union_code {B : ℕ → Marked M Word} (a : IFun z B) :
    ∃ A : Basis, pool M A ∈ M ∧ basicOpen A = ⋃ i, basicOpen (B i).val := by
  let A := fun w => ∃ i, (B i).val w
  have p : IPred z A := ((a.comp (IFun.snd z Word ℕ)).mark (IFun.fst z Word ℕ)).ex
  refine ⟨A,p.mem,?_⟩
  ext x
  constructor
  · rintro ⟨w,⟨i,h⟩,t⟩
    exact Set.mem_iUnion.mpr ⟨i,w,h,t⟩
  · intro h
    obtain ⟨i,w,r,t⟩ := Set.mem_iUnion.mp h
    exact ⟨w,⟨i,r⟩,t⟩

theorem closed_residual {B : ℕ → Marked M Word} (a : IFun z B)
    (pos : fairHaar (⋂ i, basicOpen (B i).val) ≠ 0) :
    ∃ A : Basis, pool M A ∈ M ∧ fairHaar (basicOpen A)ᶜ ≠ 0 ∧
      ∀ x, x ∉ basicOpen A → ∀ i, x ∈ basicOpen (B i).val := by
  obtain ⟨k,l⟩ := ENNReal.exists_inv_two_pow_lt pos
  obtain ⟨n,hn,sm⟩ := internal_stages a k
  obtain ⟨D,hD,eD⟩ := a.missesCode hn
  obtain ⟨A,ha,e⟩ := open_union_code hD
  have eq : basicOpen A = ⋃ i, (stageOpen (B i).val (n i))ᶜ := by
    simp_rw [e,eD,misses_eq]
  let U := ⋂ i, basicOpen (B i).val
  let V := ⋃ i, basicOpen (B i).val \ stageOpen (B i).val (n i)
  have lt : fairHaar V < fairHaar U :=
    (((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum sm)).trans_eq (tiny_sum k)).trans_lt l
  refine ⟨A,ha,?_,?_⟩
  · intro zero
    have sub : U ⊆ V ∪ (basicOpen A)ᶜ := by
      intro x hx
      by_cases t : x ∈ basicOpen A
      · rw [eq] at t
        obtain ⟨i,u⟩ := Set.mem_iUnion.mp t
        exact Or.inl (Set.mem_iUnion.mpr ⟨i,Set.mem_iInter.mp hx i,u⟩)
      exact Or.inr t
    have h := (measure_mono sub).trans (measure_union_le (μ:=fairHaar) _ _)
    rw [zero,add_zero] at h
    exact lt.not_ge h
  · intro x hx i
    rw [eq] at hx
    rw [basic_stages]
    exact Set.mem_iUnion.mpr ⟨n i,not_not.mp (fun h => hx (Set.mem_iUnion.mpr ⟨i,h⟩))⟩

end IU821Internal

