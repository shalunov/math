import IU13BNativeRule5RankOps
import SharpRelativization

/- The rank comparison from RelayActualRankStageNative and the literal
formulas from IU13BNativeElasticFrameCodes in the isolated Rule 5 namespace.
The prefix is quantified over internal indices, slot by slot. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

variable {M : ZFCModel.{0}}

theorem ordinal_outside_own_rank {θ H a : M.obj} (o : M.Ordinal θ) (h : levels M θ H)
    (aθ : M.mem a (M.succ θ)) : ¬ M.mem a (M.app H a) := by
  intro bad
  obtain ⟨D,dd⟩ := M.cut (M.succ θ) (M.env H)
    (fun q => ∃ A, M.atPair (q 1) (q 0) A ∧ M.mem (q 0) A) (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x (M.succ θ) ∧
    ∃ A, M.atPair H x A ∧ M.mem x A at dd
  obtain ⟨B,hm⟩ := h.1
  obtain ⟨b,bb,least⟩ := M.laws.foundation D
    (nonempty_set ((dd a).mpr ⟨aθ,_,(hm.2 _ aθ).2,bad⟩))
  obtain ⟨bθ,F,atF,bF⟩ := (dd _).mp bb
  rw [← map_at hm atF] at bF
  obtain ⟨c,cb,bc⟩ := (h.2 _ bθ _).mp bF
  have cθ := below_top (below_le o bθ cb)
  exact least _ cb ((dd _).mpr ⟨cθ,_,(hm.2 _ cθ).2,bc _ cb⟩)

theorem ordinal_in_actual_rank {θ H κ a : M.obj} (o : M.Ordinal θ) (h : levels M θ H)
    (κθ : M.mem κ (M.succ θ)) (oa : M.Ordinal a) (ar : M.mem a (M.app H κ)) :
    M.mem a κ := by
  obtain ⟨b,bκ,ab⟩ := (h.2 _ κθ _).mp ar
  have ob := ord_mem (ordinal_le o κθ) bκ
  have bθ := below_top (below_le o κθ bκ)
  rcases ord_compare oa ob with ba|lt
  · rcases ord_compare ob oa with ab'|lt
    · have eq : a = b := M.laws.ext _ _ (fun x => ⟨ab' x,ba x⟩)
      exact eq.symm ▸ bκ
    · exact (ordinal_outside_own_rank o h bθ (ab _ lt)).elim
  · exact (ordinal_le o κθ).1 _ bκ _ lt


/-- The maximum ordinal in the successor level is β, also for successor β. -/
theorem native_largest_ordinal {θ W β : V.obj}
    (ho : V.Ordinal θ) (w : levels V θ W) (nθ : V.mem (V.succ β) (V.succ θ)) :
    V.Ordinal β ∧ V.mem β (V.app W (V.succ β)) ∧
      ∀ y, V.mem y (V.app W (V.succ β)) → V.Ordinal y → y = β ∨ V.mem y β := by
  refine ⟨ord_mem ho (below_le ho nθ (at_top _ _)),w.ordinals ho nθ _ (at_top _ _),?_⟩
  intro y yu oy
  exact ((V.mem_succ _ _).mp (ordinal_in_actual_rank ho w nθ oy yu)).elim Or.inr Or.inl

theorem native_inside_value_iff {θ W β : V.obj}
    (ho : V.Ordinal θ) (w : levels V θ W) (nθ : V.mem (V.succ β) (V.succ θ))
    {x : V.obj} :
    (∃ y, V.mem y (V.app W (V.succ β)) ∧ V.mem x y) ↔ V.mem x (V.app W β) := by
  constructor
  · rintro ⟨y,yu,xy⟩
    obtain ⟨a,an,ya⟩ := (w.2 _ nθ _).mp yu
    rcases (V.mem_succ _ _).mp an with an|rfl
    · exact w.mono ho (below_top (below_le ho nθ (at_top _ _))) an _ (ya _ xy)
    · exact ya _ xy
  · intro xv
    exact ⟨V.app W β,(w.2 _ nθ _).mpr ⟨β,at_top _ _,fun _ t => t⟩,xv⟩

/-- No external enumeration of q, and no need for h itself to lie in the successor level. -/
theorem native_inside_prefix_iff {θ W β q h : V.obj}
    (ho : V.Ordinal θ) (w : levels V θ W) (nθ : V.mem (V.succ β) (V.succ θ)) :
    (∀ i, V.mem i q → ∃ y, V.mem y (V.app W (V.succ β)) ∧ V.mem (V.app h i) y) ↔
    ∀ i, V.mem i q → V.mem (V.app h i) (V.app W β) := by
  exact ⟨fun f i hi => (native_inside_value_iff ho w nθ).mp (f i hi),
    fun f i hi => (native_inside_value_iff ho w nθ).mpr (f i hi)⟩

private def fNot (p : Formula) : Formula := .imp p .bot
private def fExists (p : Formula) : Formula := fNot (.all (fNot p))
private def fAnd (p q : Formula) : Formula := fNot (.imp p (fNot q))
private def fOr (p q : Formula) : Formula := .imp (fNot p) q

private theorem readExists {X : Type} (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (p : Formula) :
    sharpClassSat r C s (fExists p) ↔ ∃ x, C x ∧ sharpClassSat r C (push x s) p := by
  classical
  unfold fExists fNot
  simp only [sharpClassSat]
  exact ⟨fun h => Classical.byContradiction (fun no => h (fun x hx b => no ⟨x,hx,b⟩)),
    fun ⟨x,hx,b⟩ h => h x hx b⟩

private theorem readAndOr {X : Type} (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (a b : Formula) :
    (sharpClassSat r C s (fAnd a b) ↔ sharpClassSat r C s a ∧ sharpClassSat r C s b) ∧
    (sharpClassSat r C s (fOr a b) ↔ sharpClassSat r C s a ∨ sharpClassSat r C s b) := by
  classical
  unfold fAnd fOr fNot
  simp only [sharpClassSat]
  have logic (A B : Prop) : (((A → B → False) → False) ↔ A ∧ B) ∧
      (((A → False) → B) ↔ A ∨ B) :=
    ⟨⟨fun h => ⟨Classical.byContradiction (fun n => h (fun x _ => n x)),
        Classical.byContradiction (fun n => h (fun _ y => n y))⟩,
      fun h k => k h.1 h.2⟩,
      ⟨fun h => (Classical.em A).elim Or.inl (fun n => .inr (h n)),
        fun h n => h.elim (fun p => (n p).elim) id⟩⟩
  exact logic _ _

private theorem readAnd {X : Type} (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (a b : Formula) :
    sharpClassSat r C s (fAnd a b) ↔ sharpClassSat r C s a ∧ sharpClassSat r C s b :=
  (readAndOr r C s a b).1

private theorem readOr {X : Type} (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (a b : Formula) :
    sharpClassSat r C s (fOr a b) ↔ sharpClassSat r C s a ∨ sharpClassSat r C s b :=
  (readAndOr r C s a b).2

private def transFormula (i : Nat) : Formula :=
  .all (.imp (.mem 0 (i+1)) (.all (.imp (.mem 0 1) (.mem 0 (i+2)))))

private def ordinalFormula (i : Nat) : Formula :=
  fAnd (transFormula i)
    (fAnd (.all (.imp (.mem 0 (i+1)) (transFormula 0)))
      (.all (.imp (.mem 0 (i+1)) (.all (.imp (.mem 0 (i+2))
        (fOr (.eq 1 0) (fOr (.mem 1 0) (.mem 0 1))))))))

private theorem readTrans {U : V.obj} (tr : V.isTrans U) {s : Nat → V.obj}
    (i : Nat) (hx : V.mem (s i) U) :
    sharpClassSat V.mem (fun x => V.mem x U) s (transFormula i) ↔ V.isTrans (s i) := by
  change (∀ x, V.mem x U → V.mem x (s i) →
    ∀ y, V.mem y U → V.mem y x → V.mem y (s i)) ↔ _
  exact ⟨fun h x xx y yy => h _ (tr _ hx _ xx) xx _ (tr _ (tr _ hx _ xx) _ yy) yy,
    fun h x _ xx y _ yy => h _ xx _ yy⟩

private theorem readOrdinal {U : V.obj} (tr : V.isTrans U) {s : Nat → V.obj}
    (i : Nat) (hx : V.mem (s i) U) :
    sharpClassSat V.mem (fun x => V.mem x U) s (ordinalFormula i) ↔ V.Ordinal (s i) := by
  unfold ordinalFormula
  rw [readAnd,readAnd,readTrans tr i hx]
  have mt : (∀ x, V.mem x U → V.mem x (s i) →
      sharpClassSat V.mem (fun x => V.mem x U) (push x s) (transFormula 0)) ↔
      (∀ x, V.mem x (s i) → V.isTrans x) := by
    exact ⟨fun h x xx => (readTrans tr 0 (tr _ hx _ xx)).mp (h _ (tr _ hx _ xx) xx),
      fun h x xU xx => (readTrans tr 0 xU).mpr (h _ xx)⟩
  have cmp : sharpClassSat V.mem (fun x => V.mem x U) s
      (.all (.imp (.mem 0 (i+1)) (.all (.imp (.mem 0 (i+2))
        (fOr (.eq 1 0) (fOr (.mem 1 0) (.mem 0 1))))))) ↔
      (∀ x y, V.mem x (s i) → V.mem y (s i) → x = y ∨ V.mem x y ∨ V.mem y x) := by
    constructor
    · intro h x y xx yy
      have r := h x (tr _ hx _ xx) xx y (tr _ hx _ yy) yy
      change sharpClassSat V.mem (fun x => V.mem x U) (push y (push x s))
        (fOr (.eq 1 0) (fOr (.mem 1 0) (.mem 0 1))) at r
      rw [readOr,readOr] at r
      exact r
    · intro h x _ xx y _ yy
      rw [readOr,readOr]
      exact h x y xx yy
  exact and_congr Iff.rfl (and_congr mt cmp)

def nativeLargestFormula : Formula :=
  fExists (fAnd (ordinalFormula 0)
    (.all (.imp (ordinalFormula 0) (fOr (.eq 0 1) (.mem 0 1)))))

/-- x belongs to V_ν iff it occurs in some object of V_(ν+1).
This expresses the lower-rank check in plain membership syntax,
without adding an inadmissible free name for V_ν. -/
def nativeInsideTwoFormula : Formula :=
  fAnd (fExists (.mem 1 0)) (fExists (.mem 2 0))

theorem native_largest_formula_realized {θ W ν : V.obj}
    (ho : V.Ordinal θ) (w : levels V θ W) (nθ : V.mem (V.succ ν) (V.succ θ))
    (s : Nat → V.obj) :
    sharpClassSat V.mem (fun x => V.mem x (V.app W (V.succ ν))) s nativeLargestFormula := by
  let U := V.app W (V.succ ν)
  have tr := w.trans ho nθ
  have vu := w.ordinals ho nθ ν (at_top _ _)
  have νθ : V.mem ν θ := below_le ho nθ (at_top _ _)
  unfold nativeLargestFormula
  apply (readExists _ _ _ _).mpr
  refine ⟨ν,vu,(readAnd _ _ _ _ _).mpr ⟨(readOrdinal tr 0 vu).mpr (ord_mem ho νθ),?_⟩⟩
  intro y yu yp
  have ordy := (readOrdinal tr 0 yu).mp yp
  have lt : V.mem y (V.succ ν) := ordinal_in_actual_rank ho w nθ ordy yu
  apply (readOr _ _ _ _ _).mpr
  exact ((V.mem_succ _ _).mp lt).elim Or.inr Or.inl

theorem native_inside_two_formula_read {θ W ν : V.obj}
    (ho : V.Ordinal θ) (w : levels V θ W) (nθ : V.mem (V.succ ν) (V.succ θ))
    (s : Nat → V.obj) :
    sharpClassSat V.mem (fun x => V.mem x (V.app W (V.succ ν))) s nativeInsideTwoFormula ↔
      V.mem (s 0) (V.app W ν) ∧ V.mem (s 1) (V.app W ν) := by
  unfold nativeInsideTwoFormula
  rw [readAnd,readExists,readExists]
  exact and_congr (native_inside_value_iff ho w nθ) (native_inside_value_iff ho w nθ)

def nativeInsideFormula : Formula := fExists (.mem 1 0)

/-- The same unary formula works at every internally indexed slot. -/
theorem native_inside_prefix_formula_read {θ W β q h : V.obj}
    (ho : V.Ordinal θ) (w : levels V θ W) (nθ : V.mem (V.succ β) (V.succ θ)) :
    (∀ i, V.mem i q → sharpClassSat V.mem (fun x => V.mem x (V.app W (V.succ β)))
      (V.env (V.app h i)) nativeInsideFormula) ↔
    ∀ i, V.mem i q → V.mem (V.app h i) (V.app W β) := by
  unfold nativeInsideFormula
  constructor
  · intro f i hi
    exact (native_inside_value_iff ho w nθ).mp ((readExists _ _ _ _).mp (f i hi))
  · intro f i hi
    exact (readExists _ _ _ _).mpr ((native_inside_value_iff ho w nθ).mpr (f i hi))

end IU13B1.RankClock.Rule5
