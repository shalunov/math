import IU4101SuccessorRecords
import IU4101MiddleLabel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries
open IU4101ParentWordLift IU4101OrdinalWords IU4101SuccessorRecords IU4101OrderedNumericWords
open IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101ParentedChildren
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 50000000
set_option maxRecDepth 14300
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem code_word_code (P : RawPlan M) (B C E : M.obj) {D w : Γ → M.obj} {r n : Γ → N M}
    (dD : V A D) (dr : Num A r) (dn : Num A n) (dw : V A w) :
    Num A (fun x => codeWord P B C E (D x) (r x) (n x) (w x)) :=
  dn.tab (name_code P B C E dD.up dr.up (dw.up.rd (Num.norm (V.last A)).v))

def concatWord (P : RawPlan M) (B C E D : M.obj) (r p n : N M) (u w : M.obj) :=
  wordAt P B C E D r (append (codeWord P B C E D r p u) (codeWord P B C E D r n w))

theorem concat_word_code (P : RawPlan M) (B C E : M.obj)
    {D u w : Γ → M.obj} {r p n : Γ → N M} (dD : V A D) (dr : Num A r)
    (dp : Num A p) (dn : Num A n) (du : V A u) (dw : V A w) :
    V A (fun x => concatWord P B C E (D x) (r x) (p x) (n x) (u x) (w x)) :=
  word_at_code P B C E dD dr (append_code
    (code_word_code P B C E dD dr dp du) (code_word_code P B C E dD dr dn dw))

theorem concat_word_read {P : RawPlan M} {B C E D u w : M.obj} {r p n : N M}
    (hu : Word (Alphabet P B C E D r) p u) (hw : Word (Alphabet P B C E D r) n w) :
    Word (Alphabet P B C E D r) (plus p n) (concatWord P B C E D r p n u w) ∧
      (∀ i : N M, i < p → read M (concatWord P B C E D r p n u w) i.v = read M u i.v) ∧
      (∀ i : N M, i < n → read M (concatWord P B C E D r p n u w) (plus p i).v = read M w i.v) := by
  let x := codeWord P B C E D r p u
  let y := codeWord P B C E D r n w
  obtain ⟨xp,xu⟩ := word_surjective hu
  obtain ⟨yn,yw⟩ := word_surjective hw
  have xy : lo (append x y) = plus p n := by rw [append_length,xp,yn]
  have row := word_at_spec P B C E D r (append x y)
  have left := word_at_spec P B C E D r x
  have right := word_at_spec P B C E D r y
  change Word (Alphabet P B C E D r) (plus p n) (wordAt P B C E D r (append x y)) ∧ _
  refine ⟨xy ▸ row.1,?_,?_⟩
  · intro i hi
    have il : i < lo x := xp.symm ▸ hi
    have bound : i < lo (append x y) := tll il (append_left x y).1
    change read M (wordAt P B C E D r (append x y)) i.v = read M u i.v
    rw [row.2 i.v bound,asN_v,(append_left x y).2 _ il]
    have v := left.2 i.v il
    rw [asN_v,xu] at v
    exact v.symm
  · intro i hi
    have ir : i < lo y := yn.symm ▸ hi
    have bound : plus p i < lo (append x y) := xy.symm ▸ plus_strict_right p hi
    change read M (wordAt P B C E D r (append x y)) (plus p i).v = read M w i.v
    rw [row.2 _ bound,asN_v,←xp,append_read_right _ _ ir]
    have v := right.2 i.v ir
    rw [asN_v,yw] at v
    exact v.symm

def renderedParent (P : RawPlan M) (B C E D : M.obj) (u r n : N M) (w : M.obj) :=
  IU311Internal.tab M n.v (fun j => liftObj P B C E D u r (read M w j))

theorem rendered_parent_code (P : RawPlan M) (B C E : M.obj) {D w : Γ → M.obj} {u r n : Γ → N M}
    (dD : V A D) (du : Num A u) (dr : Num A r) (dn : Num A n) (dw : V A w) :
    V A (fun x => renderedParent P B C E (D x) (u x) (r x) (n x) (w x)) :=
  IU311Internal.vTab dn.v (lift_obj_code P B C E dD.up (dw.up.rd (V.last A)) du.up dr.up)

theorem rendered_parent_whole {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D w : M.obj} {u r n : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r))
    (hw : Word (Alphabet P B C E D u) n w) :
    Word (Alphabet P B C E D r) n (renderedParent P B C E D u r n w) ∧
      ∀ i, M.mem i n.v → Lift (P:=P) B C E D u r (read M w i) (read M (renderedParent P B C E D u r n w) i) := by
  let d := lift_obj_code P B C E (V.const D) ((V.const w).rd (V.root M)) (Num.const u) (Num.const r)
  have spec := IU311Internal.tab_spec n.v d
  have law (i : M.obj) (hi : M.mem i n.v) := spec.2 i hi
  have typed (i : M.obj) (hi : M.mem i n.v) :
      ∃ a, read M w i = symbolAt P B C E D u a ∧
        read M (renderedParent P B C E D u r n w) i = liftAt P B C E D u r a := by
    obtain ⟨a,ev⟩ := (alphabet_members P B C E D u _).mp (hw.2 i hi)
    exact ⟨a,ev,(law i hi).trans (lift_obj_read ha ua ra ur ⟨a,ev,rfl⟩)⟩
  refine ⟨⟨spec.1,fun i hi => ?_⟩,typed⟩
  obtain ⟨a,_,ev⟩ := typed i hi
  exact (alphabet_members P B C E D r _).mpr ⟨liftName P u r a,ev⟩

def freeBody (P : RawPlan M) (B C E D : M.obj) (u r p n : N M) (parent main : M.obj) :=
  concatWord P B C E D r p n (renderedParent P B C E D u r p parent) main

def startLabel (parentLabel numeral length : N M) :=
  cp parentLabel (cp numeral length)

theorem start_label_exact {p m n p' m' n' : N M} :
    startLabel p m n = startLabel p' m' n' ↔ p = p' ∧ m = m' ∧ n = n' := by
  constructor
  · intro e
    have ep := congrArg lo e
    have em := congrArg (fun x => lo (hi x)) e
    have en := congrArg (fun x => hi (hi x)) e
    simpa only [startLabel,lo_cp,hi_cp] using And.intro ep (And.intro em en)
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/-- At each true allowed ordinal parent draw the original lifted parent
    word in order, then any requested main word, with no triples. This
    is the child form used once the actual limit messages are assembled;
    it does not assert that the global chart hits a prescribed open set. -/
theorem no_triple_parented_child {P : RawPlan M} (ha : IU4102.ord P.a)
    {B C E D parent main : M.obj} {u s r p n : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r))
    (hp : Word (Alphabet P B C E D u) p parent) (hn : Word (Alphabet P B C E D r) n main)
    (m : N M) :
    LogicalRecord P B C E D s r
      (M.ordered m.v (M.ordered (M.ordered n.v main) (M.ordered (0 : N M).v M.empty))) ∧
    Word (Alphabet P B C E D r) (plus p n) (freeBody P B C E D u r p n parent main) ∧
    (∀ i : N M, i < p → Lift (P:=P) B C E D u r (read M parent i.v)
      (read M (freeBody P B C E D u r p n parent main) i.v)) ∧
    (∀ i : N M, i < n → read M (freeBody P B C E D u r p n parent main) (plus p i).v = read M main i.v) := by
  obtain ⟨lifted,rd⟩ := rendered_parent_whole ha ua ra ur hp
  obtain ⟨leg,pre,tail⟩ := concat_word_read lifted hn
  refine ⟨no_triples_record hn m,leg,fun i hi => ?_,tail⟩
  have e := pre i hi
  change read M (freeBody P B C E D u r p n parent main) i.v =
    read M (renderedParent P B C E D u r p parent) i.v at e
  rw [e]
  exact rd i.v hi

end IU4101ParentedChildren
