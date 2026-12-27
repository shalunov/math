import IU611BorelDown

/-! Local pruning. A Cantor parameter specifies one entire truth set.
For a union keep the first true child for some parameter. At a
complement keep its only child regardless of that child's truth value. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {l n u : M.obj}

theorem truthIndex (hc : Cantor M c) (k : CodeFor M a d t l f n) :
    ∃ h, M.Map h c (M.power t) ∧ ∀ x, Baire M x → ∀ v, Evaluation M d t l f n x v →
      ∃ y, M.mem y c ∧ M.atPair h y v := by
  obtain ⟨b,hb⟩ := powerMaps M.omega M.omega
  obtain ⟨_,h₀⟩ := zeroStream hb
  obtain ⟨g,hg,o⟩ := ((streamsSmall (fun i hi => (hb i).mp hi)).real hc).total
    (fun e => z.empty_spec _ (e ▸ h₀))
  let R := fun y v => ∃ x, M.atPair g y x ∧ Evaluation M d t l f n x v
  have dr : DefRel M R := by
    apply D.binary;unfold R
    apply D.ex
    apply D.and (D.edge (Context.constant _ g) (there (there root)) here)
    apply D.treeEval <;> first | exact fun _ => k.1.2.2.2.2.2.2.2.1 | fo
  have ex (y) (hy : M.mem y c) : ∃ v, M.mem v (M.power t) ∧ R y v := by
    obtain ⟨v,hv,_⟩ := k.2 _ ((hb _).mp (hg.2 _ hy).1)
    exact ⟨_,(z.power_spec ..).mpr hv.1,_,(hg.2 _ hy).2,hv⟩
  have un (y) (_ : M.mem y c) (v w) (_ : M.mem v (M.power t)) (_ : M.mem w (M.power t))
      (p : R y v) (q : R y w) : v = w := by
    obtain ⟨i,hi,pi⟩ := p
    obtain ⟨j,hj,qj⟩ := q
    rw [(val (graph hg) hi).2] at pi;rw [(val (graph hg) hj).2] at qj
    exact evaluationUnique k.1 pi qj
  obtain ⟨p,hp,e⟩ := makeGraph dr ex un
  refine ⟨_,hp,fun x hx v hv => ?_⟩
  obtain ⟨y,hy,rfl⟩ := o _ ((hb _).mpr hx)
  rw [←un _ hy _ _ (hp.2 _ hy).1 ((z.power_spec ..).mpr hv.1) (e _ hy)
    ⟨_,(hg.2 _ hy).2,hv⟩]
  exact ⟨_,hy,(hp.2 _ hy).2⟩

def Witness (M : Sets.{u}) (d t n v s i j : M.obj) :=
  ∃ u, M.mem u t ∧ Child M d s u ∧ (M.mem s n ∨ M.mem u v) ∧ M.atPair u i j

def Pick (M : Sets.{u}) (d t n v s i u : M.obj) :=
  (M.mem s n ∨ M.mem u v) ∧ ∀ j, M.atPair u i j →
    ∀ k, M.mem k j → ¬ Witness M d t n v s i k

theorem D.witness {d t n v s i j : α → M.obj} (hd : E.V d) (ht : E.V t) (hn : E.V n)
    (hv : E.V v) (hs : E.V s) (hi : E.V i) (hj : E.V j) :
    D E (fun x => Witness M (d x) (t x) (n x) (v x) (s x) (i x) (j x)) := by
  unfold Witness;repeat' first | apply D.child | foStep

theorem D.pick {d t n v s i u : α → M.obj} (hd : E.V d) (ht : E.V t) (hn : E.V n)
    (hv : E.V v) (hs : E.V s) (hi : E.V i) (hu : E.V u) :
    D E (fun x => Pick M (d x) (t x) (n x) (v x) (s x) (i x) (u x)) := by
  unfold Pick;repeat' first | apply D.witness | foStep

theorem pickExists (hd : M.Ordinal d) (hs : M.Map s i d) (hu : M.mem u t)
    (e : Child M d s u) (p : M.mem s n ∨ M.mem u v) :
    ∃ w, M.mem w t ∧ Child M d s w ∧ Pick M d t n v s i w := by
  have ds : D (Context.base M) (Witness M d t n v s i) := by
    apply D.witness <;> fo
  have hi : M.mem i (M.succ i) := succMem.mpr (.inr rfl)
  obtain ⟨h,k⟩ := (childLength e hs).2 _ hi
  obtain ⟨j,_,⟨w,hw,l,q,r⟩,mn⟩ := leastOrd ds ⟨_,memberOrd hd h,_,hu,e,p,k⟩
  refine ⟨w,hw,l,q,fun j' hj' => ?_⟩
  have g := graph (childLength l hs)
  rw [(val g hj').2,←(val g r).2]
  exact mn

theorem pickUnique (hd : M.Ordinal d) (hs : M.Map s i d) (hu : M.mem u t) (hw : M.mem w t)
    (e : Child M d s u) (l : Child M d s w) (p : Pick M d t n v s i u)
    (q : Pick M d t n v s i w) : u = w := by
  have hi : M.mem i (M.succ i) := succMem.mpr (.inr rfl)
  obtain ⟨h,k⟩ := (childLength e hs).2 _ hi
  obtain ⟨h',k'⟩ := (childLength l hs).2 _ hi
  apply childEq e l hs
  exact (hd.2.2 _ _ h h').resolve_right fun o => o.elim
    (fun lt => q.2 _ k' _ lt ⟨_,hu,e,p.1,k⟩) (fun lt => p.2 _ k _ lt ⟨_,hw,l,q.1,k'⟩)

end IU611.L
