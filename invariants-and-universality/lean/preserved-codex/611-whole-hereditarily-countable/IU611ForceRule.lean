import IU611Progress

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Opposes (M : Sets.{u}) (g p : M.obj) (a : M.obj → Prop) :=
  ∀ q, M.mem q g → M.sub q p → ∀ r, M.mem r g → M.sub q r → ¬ a r

def ErrorAt (M : Sets.{u}) (w p : M.obj) :=
  ∃ i j k a, M.atPair w i a ∧ M.mem j M.two ∧ M.mem k M.two ∧
    Locks M p i j k ∧ ¬ Digit M j k a

def Clause (M : Sets.{u}) (d t l f n g v s p : M.obj) :=
  (M.mem s l ∧ ∃ w, M.atPair f s w ∧ Opposes M g p (ErrorAt M w)) ∨
  (M.mem s n ∧ ∃ i, M.mem i t ∧ Child M d s i ∧ Opposes M g p (M.atPair v i)) ∨
  (¬ M.mem s l ∧ ¬ M.mem s n ∧ ∃ i, M.mem i t ∧ Child M d s i ∧ M.atPair v i p)

def Table (M : Sets.{u}) (d t l f n g a v : M.obj) :=
  M.sub a t ∧ ∀ s, M.mem s a →
    (∀ i, M.mem i t → Child M d s i → M.mem i a) ∧
    ∀ p, M.mem p g → (M.atPair v s p ↔ Clause M d t l f n g v s p)

theorem errorD {w p : α → M.obj} (hw : E.V w) (hp : E.V p) :
    L.D E (fun i => ErrorAt M (w i) (p i)) := by
  unfold ErrorAt Locks Digit;repeat' foStep

theorem clauseD {d t l f n g v s p : α → M.obj} (hd : E.V d) (ht : E.V t)
    (hl : E.V l) (hf : E.V f) (hn : E.V n) (hg : E.V g) (hv : E.V v)
    (hs : E.V s) (hp : E.V p) :
    L.D E (fun i => Clause M (d i) (t i) (l i) (f i) (n i) (g i) (v i) (s i) (p i)) := by
  unfold Clause Opposes;repeat' first | apply errorD | apply L.D.child | foStep

theorem tableD {d t l f n g a v : α → M.obj} (hd : E.V d) (ht : E.V t)
    (hl : E.V l) (hf : E.V f) (hn : E.V n) (hg : E.V g) (ha : E.V a) (hv : E.V v) :
    L.D E (fun i => Table M (d i) (t i) (l i) (f i) (n i) (g i) (a i) (v i)) := by
  unfold Table;repeat' first | apply clauseD | apply L.D.child | foStep

omit z in
theorem oppositeIff {A B : M.obj → Prop} (h : ∀ p, M.mem p g → (A p ↔ B p)) :
    Opposes M g p A ↔ Opposes M g p B :=
  ⟨fun a q u v r i j h' => a q u v r i j ((h _ i).mpr h'),
   fun a q u v r i j h' => a q u v r i j ((h _ i).mp h')⟩

omit z in
theorem sameClause (hp : M.mem p g)
    (h : ∀ i, M.mem i t → Child M d s i → ∀ a, M.mem a g → (M.atPair v i a ↔ M.atPair w i a)) :
    Clause M d t l f n g v s p ↔ Clause M d t l f n g w s p := by
  unfold Clause
  refine or_congr Iff.rfl (or_congr (and_congr Iff.rfl ?_)
    (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  · exact exists_congr fun _ => and_congr_right fun b => and_congr_right fun c =>
      oppositeIff (h _ b c)
  exact exists_congr fun _ => and_congr_right fun b => and_congr_right fun c => h _ b c _ hp

theorem Table.agree (tree : SyntaxTree M d t l f n) (u : Table M d t l f n g a v)
    (k : Table M d t l f n g b w) (ha : M.mem s a) (hb : M.mem s b) (hp : M.mem p g) :
    M.atPair v s p ↔ M.atPair w s p := by
  let Bad := fun i => M.mem i b ∧ ∃ q, M.mem q g ∧ ¬ (M.atPair v i q ↔ M.atPair w i q)
  obtain ⟨m,h⟩ := separate a (P:=Bad) (by unfold Bad;repeat' foStep)
  apply Classical.byContradiction
  intro bad
  have hs := (h _).mpr ⟨ha,hb,_,hp,bad⟩
  obtain ⟨i,hi,low⟩ := tree.2.2.2.2.1 m (fun _ e => u.1 _ ((h _).mp e).1)
    (fun e => z.empty_spec _ (e ▸ hs))
  obtain ⟨ia,ib,q,hq,no⟩ := (h _).mp hi
  apply no
  rw [(u.2 i ia).2 _ hq,(k.2 i ib).2 _ hq]
  apply sameClause hq
  intro j hj c r hr
  exact Classical.byContradiction fun e =>
    low _ ((h j).mpr ⟨(u.2 _ ia).1 _ hj c,(k.2 _ ib).1 _ hj c,_,hr,e⟩) c

theorem edges (a b : M.obj) {R : M.obj → M.obj → Prop} (dr : DefRel M R) :
    ∃ v, ∀ i p, M.mem i a → M.mem p b → (M.atPair v i p ↔ R i p) := by
  obtain ⟨v,k⟩ := separate (rect M a b)
    (P:=fun t => ∃ i p, t = M.ordered i p ∧ R i p)
    (by repeat' first | apply two dr | foStep)
  refine ⟨v,?_⟩
  intro i p hi hp
  rw [Sets.atPair,k,and_iff_right (rectMem hi hp)]
  refine ⟨?_,fun w => ⟨_,_,rfl,w⟩⟩
  rintro ⟨_,_,e,w⟩
  obtain ⟨rfl,rfl⟩ := orderedEq.mp e
  exact w

end IU611.Fusion
