import IU611MartinParameters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- Total evaluation in ZF alone by uniting compatible partial
evaluations. This is needed inside local models lacking determinacy. -/

def RuleAt (M : Sets.{u}) (d t l f n x v s : M.obj) :=
  (M.mem s l ∧ ∃ w, M.atPair f s w ∧ M.sub w x) ∨
  (M.mem s n ∧ ∃ i, M.mem i t ∧ Child M d s i ∧ ¬ M.mem i v) ∨
  (¬ M.mem s l ∧ ¬ M.mem s n ∧ ∃ i, M.mem i t ∧ Child M d s i ∧ M.mem i v)

def Part (M : Sets.{u}) (d t l f n x a v : M.obj) :=
  M.sub a t ∧ ∀ s, M.mem s a →
    (∀ i, M.mem i t → Child M d s i → M.mem i a) ∧
    (M.mem s v ↔ RuleAt M d t l f n x v s)

theorem partD {d t l f n x a v : α → M.obj}
    (hd : E.V d) (ht : E.V t) (hl : E.V l) (hf : E.V f) (hn : E.V n)
    (hx : E.V x) (ha : E.V a) (hv : E.V v) :
    D E (fun i => Part M (d i) (t i) (l i) (f i) (n i) (x i) (a i) (v i)) := by
  unfold Part RuleAt;repeat' first | apply D.child | foStep

omit z in
theorem sameRule (p : ∀ i, M.mem i t → Child M d s i → (M.mem i v ↔ M.mem i w)) :
    RuleAt M d t l f n x v s ↔ RuleAt M d t l f n x w s := by
  unfold RuleAt
  refine or_congr Iff.rfl (or_congr (and_congr Iff.rfl ?_)
    (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  · exact exists_congr fun _ => and_congr_right fun h => and_congr_right fun k => not_congr (p _ h k)
  exact exists_congr fun _ => and_congr_right fun h => and_congr_right fun k => p _ h k

theorem Part.agree (tree : SyntaxTree M d t l f n) (p : Part M d t l f n x a v)
    (q : Part M d t l f n x b w) (ha : M.mem s a) (hb : M.mem s b) :
    M.mem s v ↔ M.mem s w := by
  obtain ⟨m,h⟩ := separate a (P:=fun i => M.mem i b ∧ ¬ (M.mem i v ↔ M.mem i w))
    (by repeat' foStep)
  apply Classical.byContradiction
  intro bad
  have hs := (h _).mpr ⟨ha,hb,bad⟩
  obtain ⟨i,hi,low⟩ := tree.2.2.2.2.1 m (fun _ e => p.1 _ ((h _).mp e).1)
    (fun e => z.empty_spec _ (e ▸ hs))
  obtain ⟨ia,ib,no⟩ := (h _).mp hi
  apply no
  rw [(p.2 i ia).2,(q.2 i ib).2]
  apply sameRule
  intro j hj c
  exact Classical.byContradiction fun e =>
    low _ ((h j).mpr ⟨(p.2 _ ia).1 _ hj c,(q.2 _ ib).1 _ hj c,e⟩) c

theorem Part.extend (h : Part M d t l f n x a v) (hs : M.mem s t) (no : ¬ M.mem s a)
    (prev : ∀ i, M.mem i t → Child M d s i → M.mem i a) :
    ∃ w, Part M d t l f n x (adjoin M s a) w := by
  obtain ⟨w,hw⟩ := separate t (P:=fun i => (M.mem i a ∧ M.mem i v) ∨
    (i = s ∧ RuleAt M d t l f n x v s)) (by unfold RuleAt;repeat' first | apply D.child | foStep)
  have keep (i) (hi : M.mem i a) : M.mem i w ↔ M.mem i v := by
    rw [hw,and_iff_right (h.1 _ hi),and_iff_right hi]
    exact or_iff_left (fun k => no (k.1 ▸ hi))
  refine ⟨w,fun i e => (adjoinH.mp e).elim (h.1 _) (fun p => p.symm ▸ hs),fun i hi => ?_⟩
  have sub (j) (hj : M.mem j t) (e : Child M d i j) : M.mem j a := by
    rcases adjoinH.mp hi with k|rfl
    · exact (h.2 _ k).1 _ hj e
    exact prev _ hj e
  refine ⟨fun _ k e => adjoinH.mpr (.inl (sub _ k e)),?_⟩
  rw [sameRule (w:=v) (fun j k e => keep j (sub _ k e))]
  rcases adjoinH.mp hi with k|rfl
  · exact (keep i k).trans (h.2 _ k).2
  rw [hw,and_iff_right hs,or_iff_right (fun p => no p.1),and_iff_right rfl]

theorem evaluationExists (tree : SyntaxTree M d t l f n) (x : M.obj) :
    ∃ v, Evaluation M d t l f n x v := by
  obtain ⟨a,ha⟩ := separate t (P:=fun i => ∃ b w, Part M d t l f n x b w ∧ M.mem i b)
    (by repeat' first | apply partD | foStep)
  obtain ⟨v,hv⟩ := separate t (P:=fun i =>
    ∃ b w, Part M d t l f n x b w ∧ M.mem i b ∧ M.mem i w)
    (by repeat' first | apply partD | foStep)
  have p : Part M d t l f n x a v := by
    refine ⟨fun _ h => ((ha _).mp h).1,fun i hi => ?_⟩
    obtain ⟨_,b,w,k,ib⟩ := (ha _).mp hi
    have keep (j) (hj : M.mem j b) : M.mem j v ↔ M.mem j w := by
      constructor
      · intro h
        obtain ⟨_,_,_,m,u,e⟩ := (hv _).mp h
        exact (m.agree tree k u hj).mp e
      exact fun h => (hv _).mpr ⟨k.1 _ hj,_,_,k,hj,h⟩
    obtain ⟨e,g⟩ := k.2 _ ib
    refine ⟨fun _ hj c => (ha _).mpr ⟨hj,_,_,k,e _ hj c⟩,?_⟩
    rw [keep i ib,g]
    exact sameRule (fun j hj c => (keep j (e _ hj c)).symm)
  have all (i) (hi : M.mem i t) : M.mem i a := by
    apply Classical.byContradiction
    intro no
    obtain ⟨m,h⟩ := separate t (P:=fun j => ¬ M.mem j a) (by repeat' foStep)
    have e := (h i).mpr ⟨hi,no⟩
    obtain ⟨s,hs,low⟩ := tree.2.2.2.2.1 m (fun _ l => ((h _).mp l).1)
      (fun k => z.empty_spec _ (k ▸ e))
    obtain ⟨st,not⟩ := (h _).mp hs
    obtain ⟨_,l⟩ := p.extend st not (fun _ hj c =>
      Classical.byContradiction fun k => low _ ((h _).mpr ⟨hj,k⟩) c)
    exact not ((ha _).mpr ⟨st,_,_,l,adjoinH.mpr (.inr rfl)⟩)
  refine ⟨_,fun _ l => ((hv _).mp l).1,fun i hi => ?_⟩
  rw [(p.2 _ (all _ hi)).2]
  refine or_congr (and_congr_right fun e => ?_) Iff.rfl
  have g := tree.2.2.2.2.2.2.2.1
  exact ⟨fun ⟨_,m,l⟩ => (val g m).2 ▸ l,fun l => ⟨_,g.2 _ e,l⟩⟩

end IU611.Martin
