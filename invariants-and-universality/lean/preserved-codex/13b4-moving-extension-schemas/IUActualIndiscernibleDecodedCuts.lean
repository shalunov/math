import IUActualIndiscernibleRootInLevel
import IUActualRelativeInterpretedTail
import IUActualIndiscernibleClubTheory

/-!
# Moving first-order truth on the level of the original root

The domain test is the public relative class formula with the actual
root as argument. Binding that argument by its unique definition leaves
every free variable and every index of the original sequence unchanged.
-/

noncomputable section
namespace IU.CardinalFoundation
open FirstOrder FirstOrder.Language Mark Relative Relative.Internal
open IndiscernibleClub IndiscernibleTerms
universe u

namespace Relative.Internal

variable {n : ℕ}

/-- Quantify the unique root before testing the relativized formula. -/
def fromRoot (φ : language.Formula (Fin n)) : language.Formula (Fin n) :=
  let pick : Fin (n+1) → Fin n ⊕ Fin 1 := Fin.cons (.inr 0) Sum.inl
  (readRoot.{u}.relabel (fun _ => Sum.inr 0) ⊓
    Formula.relabel pick (restrictTo classFor.{u} φ)).iExs (Fin 1)

theorem realize_fromRoot {M : Type*} [language.Structure M] (φ : language.Formula (Fin n))
    (x : M) (hx : ∀ y : M, readRoot.{u}.Realize ![y] ↔ y = x) (v : Fin n → M) :
    (fromRoot.{u} φ).Realize v ↔ Formula.Realize (restrictTo classFor.{u} φ) (Fin.cons x v) := by
  rw [fromRoot,Formula.realize_iExs]
  have spec (w : Fin 1 → M) :
      (Sum.elim v w ∘ (fun _ : Fin 1 => Sum.inr 0)) = ![w 0] :=
    funext fun j => by rw [Fin.eq_zero j]; rfl
  simp only [Formula.realize_inf, Formula.realize_relabel,spec,hx,Fin.comp_cons,
    Sum.elim_inr,Sum.elim_comp_inl]
  exact ⟨fun ⟨w,e,h⟩ => e ▸ h,fun h => ⟨fun _ => x,rfl,h⟩⟩

private theorem class_eq {A X Y : ZFSet.{u}} (x : X) (sub : Y ⊆ X)
    (test : ∀ y : X, @Formula.Realize language _ (structureOn A X) _
      classFor.{u} ![y,x] ↔ y.val ∈ Y) :
    inner A X classFor.{u} x = Y := by
  apply ZFSet.ext
  intro z
  have t (h : z ∈ X) := (inner_spec A X classFor.{u} x ⟨z,h⟩).trans (test ⟨z,h⟩)
  exact ⟨fun hz => (t (ZFSet.sep_subset hz)).mp hz,fun hz => (t (sub hz)).mpr hz⟩

namespace World
attribute [local instance] structureOnX
variable (W : World.{u}) (x : W.X)
  (root : ∀ y : W.X, readRoot.{u}.Realize ![y] ↔ y.val = x.val)

theorem class_eq_root :
    inner W.A W.X classFor.{u} x = W.level x.val W.κ.ord :=
  class_eq x (W.classFor_subset x) (fun y => W.classFor_iff y x)

include root in
theorem root_at_cut {a : Ordinal.{u}} {C : ZFSet.{u}}
    (e : Elementary C (W.level C a) W.A W.X) :
    x.val ∈ W.level C a := by
  obtain ⟨v,hv⟩ := (W.reflect_block e readRoot.{u}).mp ⟨![x],(root x).mpr rfl⟩
  have h := (e.choose_spec _ v).mpr hv
  have eq : inclusion e.choose ∘ v = ![inclusion e.choose (v 0)] := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  rw [eq] at h
  exact (root _ |>.mp h) ▸ (v 0).property

include root in
theorem read_inner {Y : ZFSet.{u}} (sub : Y ⊆ W.X)
    (eq : inner W.A W.X classFor.{u} x = Y)
    (φ : language.Formula (Fin n)) (v : Fin n → ↥Y) :
    (fromRoot.{u} φ).Realize (inclusion sub ∘ v) ↔
      @Formula.Realize language _ (structureOn x.val Y) _ φ v := by
  subst Y
  exact (realize_fromRoot φ x (fun y => (root y).trans Subtype.ext_iff.symm) _).trans
    (restriction_formula classFor.{u} x φ v)

include root in
theorem root_elementary {a : Ordinal.{u}} (ha : a < W.κ.ord)
    (e : Elementary W.A (W.level W.A a) W.A W.X) :
    W.level x.val a = W.level x.val W.κ.ord ∩ W.level W.A a ∧
    Elementary x.val (W.level x.val a) x.val (W.level x.val W.κ.ord) := by
  let y : W.level W.A a := ⟨_,W.root_at_cut x root e⟩
  have low : inner W.A (W.level W.A a) classFor.{u} y = W.level x.val a :=
    class_eq y (W.lower_classFor_subset ha e y) (fun z => W.lower_classFor ha e z y)
  have t := inner_elementary classFor.{u} e e.choose y
  have high : inner W.A W.X classFor.{u} (inclusion e.choose y) = W.level x.val W.κ.ord :=
    W.class_eq_root x
  rw [low,high] at t
  exact t

include root in
theorem root_tail {Y : ZFSet.{u}} {C : Set Ordinal.{u}} {a : Ordinal.{u}}
    (tail : TailOver W.A W.X Y C a) : TailOver x.val (W.level x.val W.κ.ord) Y C a := by
  intro n m f g hf hg cf cg φ v w slots
  have read := W.read_inner x root (W.classFor_subset x) (W.class_eq_root x) φ
  refine (read v).symm.trans (Iff.trans ?_ (read w))
  apply tail f g hf hg cf cg
  intro j
  rcases slots j with ⟨e,h⟩|h
  · exact .inl ⟨congrArg (inclusion _) e,h⟩
  · exact .inr h

include root in
/-- Same q, with the identical ordinal at every original index.
The tail law is for all formulas on the literal level of x. -/
theorem root_sequence {δ : Ordinal.{u}} {p : Index.{u} ↪ ↥W.X}
    (early : EarlyPoints W.level W.A δ W.κ.ord p) :
    let q := W.retypePoints x.val p early.ord
    (∀ c, (q c).val = (p c).val) ∧ EarlyPoints W.level x.val δ W.κ.ord q ∧
    ∀ c, let a := (p c).val.rank
      x.val ∈ W.level W.A a ∧ W.level x.val a = W.level x.val W.κ.ord ∩ W.level W.A a ∧
      ∀ d, TailOver x.val (W.level x.val (p d).val.rank) (p c).val (cutsOf (level := W.level) (A := W.A) (κ := W.κ) p) (p c).val.rank := by
  have elem (c) := W.root_elementary x root
    ((ZFSet.rank_lt_of_mem (p c).property).trans_eq (W.H.rank_eq _ _)) (early.elem c)
  refine ⟨fun c => W.retypePoints_val _ _ _ c,
    ⟨W.retypePoints_increasing _ _ _ early.increasing,?_,early.ord,early.early,fun c => (elem c).2⟩,
    fun c => ⟨W.root_at_cut x root (early.elem c),(elem c).1,
      fun d => down_tail (elem d).2 (W.root_tail x root (early_tail early c)) (Set.Subset.refl _)⟩⟩
  intro c n f g hf hg cf cg m φ v w slots
  have read := W.read_inner x root (W.classFor_subset x) (W.class_eq_root x) φ
  exact (read v).symm.trans ((early.tail c f g hf hg cf cg _ _ _
    (W.lift_tail_slots p early.ord (W.classFor_subset x) c f g v w slots)).trans (read w))

end World
end Relative.Internal
end IU.CardinalFoundation

namespace IU.CardinalFoundation.IndiscernibleClub
open FirstOrder FirstOrder.Language Relative Mark Inside
universe u
variable {A X Y : ZFSet.{u}} {C : Set Ordinal.{u}} {a : Ordinal.{u}}

def Slots {n m : ℕ} (Y : ZFSet.{u}) (f g : Fin n → Ordinal.{u}) (v w : Fin m → ↥X) :=
  ∀ j, (v j = w j ∧ (v j).val ∈ Y) ∨
    ∃ i, (v j).val = (f i).toZFSet ∧ (w j).val = (g i).toZFSet

/-- The bound slots here are de Bruijn variables. Quantification in the
input syntax is unrestricted. Both blocks can refer to the same point. -/
theorem TailOver.blocks (h : TailOver A X Y C a) {n m k : ℕ} (f g : Fin n → Ordinal.{u})
    (hf : StrictMono f) (hg : StrictMono g)
    (cf : ∀ i, f i ∈ C ∧ a ≤ f i) (cg : ∀ i, g i ∈ C ∧ a ≤ g i)
    (φ : language.BoundedFormula (Fin m) k) (v w : Fin m → ↥X) (p q : Fin k → ↥X)
    (hv : Slots Y f g v w) (hp : Slots Y f g p q) :
    @BoundedFormula.Realize language _ (structureOn A X) _ _ φ v p ↔
      @BoundedFormula.Realize language _ (structureOn A X) _ _ φ w q := by
  let := structureOn A X
  have eq := h f g hf hg cf cg (φ.toFormula.relabel finSumFinEquiv)
    (Sum.elim v p ∘ finSumFinEquiv.symm) (Sum.elim w q ∘ finSumFinEquiv.symm) (by
      intro j
      simp only [Function.comp_apply]
      cases finSumFinEquiv.symm j with
      | inl i => exact hv i
      | inr i => exact hp i)
  simpa only [Formula.realize_relabel,BoundedFormula.realize_toFormula,
    Function.comp_def,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using eq

/-- A single earlier cut suffices for all finite arities at once. -/
theorem Club.longCut {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) (hc : Club κ C) :
    ∃ b ∈ C, ∀ n : ℕ, ∃ f : Fin n → Ordinal.{u}, StrictMono f ∧ ∀ i, f i ∈ C ∧ f i < b := by
  choose f hf cf using fun n => hc.tuple hκ n
  choose t ht lt using fun n => hc.beyond hκ (f n) (cf n)
  let s (i : ULift.{u} ℕ) := t i.down
  have small : (⨆ i, s i) < κ.ord := by
    refine Ordinal.iSup_lt_of_lt_cof (f := s) ?_ (fun i => hc.1 _ (ht i.down))
    rw [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0]
    exact hκ.aleph0_lt.trans_le hκ.le_cof_ord
  obtain ⟨b,hb,h⟩ := hc.2.1 _ small
  exact ⟨b,hb,fun n => ⟨f n,hf n,fun i => ⟨cf n i,
    (lt n i).trans ((Ordinal.le_iSup s ⟨n⟩).trans_lt h)⟩⟩⟩

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Cardinal.{u}}
  {β : Ordinal.{u}}

/-- The truth of any query over names through β is decided on the
specified tail, including the case of no moving coordinates. -/
theorem Query.onTail (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (hc : Club κ C) (ba : β < a) (ha : a < κ.ord)
    (tail : TailOver A (level A κ.ord) (level A a) C a)
    (q : Query β) (f : Fin q.n → Ordinal.{u}) (hf : StrictMono f)
    (cf : ∀ i, f i ∈ C ∧ a ≤ f i) (v : Fin q.m → ↥(level A κ.ord))
    (hv : ∀ j, (v j).val = q.input f j) :
    q.full κ A (level A κ.ord) ↔
      @Formula.Realize language _ (structureOn A (level A κ.ord)) _ q.φ v := by
  have cmp (g : Fin q.n → Ordinal.{u}) (hg : StrictMono g)
      (cg : ∀ i, g i ∈ C ∩ Set.Ioi a) (w : Fin q.m → ↥(level A κ.ord))
      (hw : ∀ j, (w j).val = q.input g j) :=
    tail f g hf hg cf (fun i => ⟨(cg i).1,le_of_lt (cg i).2⟩) q.φ v w (by
      intro j
      have ev := hv j
      have ew := hw j
      unfold input at ev ew
      cases t : q.arg j with
      | inl i =>
        rw [t] at ev ew
        exact .inr ⟨i,ev,ew⟩
      | inr i =>
        rw [t] at ev ew
        have hi : (i : Ordinal) < β + 1 := i.toOrd.property
        have hi := hi.trans_eq (Order.succ_eq_add_one β).symm
        exact .inl ⟨Subtype.ext (ev.trans ew.symm),ev.symm ▸
          (H.toZFSet_mem_iff A).mpr ((Order.lt_succ_iff.mp hi).trans_lt ba)⟩)
  constructor
  · rintro ⟨D,hd,all⟩
    obtain ⟨g,hg,cg⟩ := (Club.inter hκ hd (hc.above ha)).tuple hκ q.n
    let w : Fin q.m → ↥(level A κ.ord) :=
      fun j => ⟨_,q.available H A (ba.trans ha) g (fun i => hd.1 _ (cg i).1) j⟩
    exact (cmp g hg (fun i => (cg i).2) w (fun _ => rfl)).mpr
      (all g hg (fun i => (cg i).1) w (fun _ => rfl))
  · exact fun t => ⟨_,hc.above ha,fun g hg cg w hw => (cmp g hg cg w hw).mp t⟩

end IU.CardinalFoundation.IndiscernibleClub
