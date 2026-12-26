import HeadShiftCost

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
open ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open IU821Internal (Piece Works onSet omitSet yesSet IFun IPred tiny)
open RawBudgetGame (Word)
open Filter Topology
open IU821Internal (stageOpen stage_iff tiny_sum tiny_pos)

namespace Window
variable (W : Window Z)

def escapeTest (g : Tape) (L : HistFn) (k : ℕ) (x : Tape) :=
  partOpen W.out k x ∨ partOpen W.out k (rawXor g x) ∨
    ∃ i < k, L i ≤ k ∧ ¬ W.reject i (L i) x (rawXor g x)

theorem escape_move (g : Tape) (L : HistFn) {k l : ℕ} {x y : Tape}
    (h : W.escapeTest g L k x) (le : k ≤ l) (t : Agree k x y) :
    W.escapeTest g L l y := by
  have b := xor_agree (agree_self k g) t
  rcases h with p|q|⟨i,hi,li,u⟩
  · exact .inl (part_mono (part_move p t) le)
  · exact .inr (.inl (part_mono (part_move q b) le))
  · exact .inr (.inr ⟨i,hi.trans_le le,li.trans le,fun v =>
      u (W.reject_grows v le_rfl (agree_restrict (agree_symm t) li)
        (agree_restrict (agree_symm b) li))⟩)

theorem escape_coded (g : R M) {L : HistFn} (hl : Num (N Z) L) :
    D ((N Z).prod (Box.real Z)) (fun t => W.escapeTest g.val L t.1 t.2.val) := by
  let R₀ := Box.real Z
  let G := (N Z).prod R₀
  have r : V G (fun t => IU1082.real t.2.val) := V.snd _ _
  have v := codeXor (V.const g.property) r
  have k : Num G (fun t => t.1) := V.fst _ _
  have a := codePart W.internalOut r (Num.const 0) k
  have b := codePart W.internalOut v (Num.const 0) k
  have i := Num.last G
  have m := hl.comp (f:=Prod.snd) i.v
  have t := W.reject_code (r.up (N Z)) (v.up (N Z)) i m
  exact a.or (b.or (D.some (N Z) ((i.lt (k.up _)).and ((m.le (k.up _)).and t.not))))

theorem escape_exists (g : Tape) (a d : ℕ) (L : HistFn)
    (mass : tiny a + tiny a < fairHaar (basicOpen W.out)ᶜ)
    (loss : fairHaar (basicOpen W.out \ stageOpen W.out d) ≤ tiny a)
    (hg : ∀ i < d, g i = false)
    (low : ∀ i, fairHaar (W.test i (L i) g) ≤ tiny (a+(i+1))) :
    ∃ x : Tape, ∀ k, ¬ W.escapeTest g L k x := by
  let U := basicOpen W.out
  let D := U \ stageOpen W.out d
  let C := fun i => W.test i (L i) g
  have meas : MeasurableSet D := (IU821Internal.basis_open W.out).measurableSet.diff
    (by
      unfold stageOpen
      exact (isOpen_biUnion fun _ _ => ClassHitTests.rawCylinder_open _).measurableSet)
  have amount : fairHaar (rawXor g ⁻¹' D) ≤ tiny a := by
    rw [← Measure.map_apply (rawXor_translate_cont g).measurable meas,
      show fairHaar.map (rawXor g) = fairHaar from
        InvariantsUniversality.JPCube.fairHaar_translate g]
    exact loss
  have bound : fairHaar (⋃ i, C i) ≤ tiny a :=
    ((measure_iUnion_le C).trans (ENNReal.tsum_le_tsum low)).trans_eq (tiny_sum a)
  by_contra h
  have sub : Uᶜ ⊆ (rawXor g ⁻¹' D) ∪ ⋃ i, C i := by
    intro x hx
    obtain ⟨k,bad⟩ := not_forall.mp (fun t => h ⟨x,t⟩)
    rcases not_not.mp bad with p|q|⟨i,_,_,u⟩
    · exact (hx ((part_all _ _).mpr ⟨k,p⟩)).elim
    · refine .inl ⟨(part_all _ _).mpr ⟨k,q⟩,fun t => hx ?_⟩
      obtain ⟨w,hw,e⟩ := (stage_iff _ _ _).mp t
      have eq : tapePrefix (rawXor g x) d = tapePrefix x d := by
        unfold tapePrefix
        congr 1
        funext j
        simp only [rawXor,hg j.val j.isLt]
        rfl
      rw [eq] at e
      exact ⟨w,hw,LocalSelection.tail_prefix_forces_cylinder e
        (LocalSelection.prefix_self_in_rawCylinder x d)⟩
    · exact .inr (mem_iUnion.mpr ⟨i,u⟩)
  exact mass.not_ge ((measure_mono sub).trans
    ((measure_union_le _ _).trans (add_le_add amount bound)))

theorem escape_internal (g : R M) {L : HistFn} (hl : Num (N Z) L)
    (h : ∃ x : Tape, ∀ k, ¬ W.escapeTest g.val L k x) :
    ∃ x : R M, x.val ∉ basicOpen W.out ∧ rawXor g.val x.val ∉ basicOpen W.out ∧
      ¬ ∃ n, W.Bond n x.val (rawXor g.val x.val) := by
  obtain ⟨x,hx⟩ := coded_outside Z (P:=W.escapeTest g.val L) (W.escape_coded g hl)
    (fun _ _ _ u => W.escape_move _ _ u (Nat.le_succ _))
    (fun _ _ _ u => W.escape_move _ _ u le_rfl) h
  refine ⟨x,?_,?_,?_⟩
  · intro t
    obtain ⟨k,p⟩ := (part_all _ _).mp t
    exact hx k (.inl p)
  · intro t
    obtain ⟨k,p⟩ := (part_all _ _).mp t
    exact hx k (.inr (.inl p))
  · rintro ⟨n,v⟩
    exact hx (n+L n+1) (.inr (.inr ⟨n,by omega,by omega,v _⟩))

end Window

theorem uniform_lower {e : Numbering A} {a : Samples A} {f : Output A hS} {W : Window Z}
    (h : ExactWindow e a f W) :
    ∃ n p : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ q, Freezes p q →
      δ ≤ fairHaar (W.test n q.unpair.1 (flips q)) := by
  obtain ⟨k,hk⟩ := ENNReal.exists_inv_two_pow_lt W.positive
  let b := k+1
  have mass : tiny b + tiny b < fairHaar (basicOpen W.out)ᶜ := by
    have eq : tiny b + tiny b = tiny k := by
      unfold b tiny
      rw [pow_succ,← mul_add,ENNReal.inv_two_add_inv_two,mul_one]
    rwa [eq]
  obtain ⟨d,loss⟩ := IU821Internal.stage_loss (B:=W.out) (tiny_pos b)
  by_contra! bad
  have go (n p : ℕ) : ∃ q, W.low b n p q := by
    obtain ⟨q,hq,t⟩ := bad n p _ (tiny_pos (b+(n+1)))
    exact ⟨q,hq,t.le⟩
  obtain ⟨g,hg,fix,L,hl,low⟩ := W.low_limit b d go
  obtain ⟨x,hx,hy,ne⟩ := W.escape_internal g hl (W.escape_exists g.val b d L mass loss fix low)
  let y : R M := ⟨rawXor g.val x.val,
    (codeXor (T:=N Z) (V.const g.property) (V.const x.property)).memM 0⟩
  apply ne
  apply (bonded h x y hx hy).mpr
  apply congrArg f.fn
  apply finite_changes
  intro i
  obtain ⟨l,hl'⟩ := hg (e.num i)
  rw [split_spec,split_spec]
  refine (finite_Iio l).subset ?_
  intro j diff
  change j < l
  by_contra! hj
  exact diff (by simp [rowsOf,y,rawXor,hl' j hj])

end InternalRHead
