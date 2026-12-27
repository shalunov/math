import IU611Selection

/-! A path uses one independent real parameter at each move. The path
relation is definable in the model. It is closed under restriction and
determines at most one node of any specified length. -/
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
variable {l n u m r : M.obj}

def Trace (M : Sets.{u}) (d t n h y s : M.obj) :=
  ∀ i p q, M.Map p i d → M.mem q t → Child M d p q → M.sub q s →
    ∀ x v, M.atPair y i x → M.atPair h x v → Pick M d t n v p i q

theorem D.trace {d t n h y s : α → M.obj} (hd : E.V d) (ht : E.V t) (hn : E.V n)
    (hh : E.V h) (hy : E.V y) (hs : E.V s) :
    D E (fun x => Trace M (d x) (t x) (n x) (h x) (y x) (s x)) := by
  unfold Trace
  repeat' first | apply D.pick | apply D.child | foStep

omit z in
theorem Trace.sub (h' : Trace M d t n h y s) (k : M.sub u s) : Trace M d t n h y u :=
  fun i p q m l e sub => h' i p q m l e (subsetTrans sub k)

theorem Trace.empty (d t n h y : M.obj) : Trace M d t n h y M.empty := by
  intro i p q m _ e sub
  exact (z.empty_spec _ (sub _ ((childLength e m).2 i (succMem.mpr (.inr rfl))).2)).elim

theorem subExtMap (hp : M.Map p i d) (hq : M.Map q i d) (hs : M.Map s j d)
    (l : M.sub p s) (k : M.sub q s) : p = q :=
  graphExt (graph hp) (graph hq) (fun _ hi =>
    (restricted (graph hs) (graph hp) l hi).trans (restricted (graph hs) (graph hq) k hi).symm)

theorem prefixIn (hp : M.Map p i d) (hq : M.Map q j d) (hs : M.Map s m d)
    (l : M.sub p s) (k : M.sub q s) (sub : M.sub i j) : M.sub p q :=
  mapSub hp hq sub (fun _ hi => (restricted (graph hs) (graph hp) l hi).trans
    (restricted (graph hs) (graph hq) k (sub _ hi)).symm)

theorem succBelow (hj : M.Ordinal j) (hi : M.mem i j) : M.sub (M.succ i) j := by
  intro x hx
  rcases succMem.mp hx with p|rfl
  · exact hj.1 _ hi _ p
  exact hi

theorem Trace.unique (tree : SyntaxTree M d t l f n) (hh : M.Map h c (M.power t))
    (hy : M.Map y M.omega c) (hs : M.mem s t) (hu : M.mem u t)
    (m : M.Map s r d) (k : M.Map u r d) (hr : M.mem r M.omega)
    (p : Trace M d t n h y s) (q : Trace M d t n h y u) : s = u := by
  apply graphExt (graph m) (graph k)
  intro j hj
  apply Classical.byContradiction
  intro bad
  let P := fun i => ∃ x z, M.atPair s i x ∧ M.atPair u i z ∧ x ≠ z
  have dp : DefPred M P := by apply D.unary;unfold P;fo
  obtain ⟨i,hi,⟨x,z₀,ex,ez,ne⟩,mn⟩ := minimal dp hj
    ⟨_,_,(m.2 _ hj).2,(k.2 _ hj).2,bad⟩
  have ro := natOrdinal hr
  have io := omegaTrans M _ hr _ hi
  obtain ⟨b,hb,bs⟩ := restrictMap m (ro.1 _ hi)
  have bu : M.sub b u := by
    apply mapSub hb k (ro.1 _ hi)
    intro a ha
    have e := ro.1 _ hi _ ha
    rw [restricted (graph m) (graph hb) bs ha]
    exact Classical.byContradiction fun neq => mn _ e ha ⟨_,_,(m.2 _ e).2,(k.2 _ e).2,neq⟩
  obtain ⟨v,hv,vs⟩ := restrictMap m (succBelow ro hi)
  obtain ⟨w,hw,wu⟩ := restrictMap k (succBelow ro hi)
  have le : M.sub i (M.succ i) := fun _ e => succMem.mpr (.inl e)
  have bv : Child M d b v := ⟨prefixIn hb hv m bs vs le,_,io,hb,hv⟩
  have bw : Child M d b w := ⟨prefixIn hb hw k bu wu le,_,io,hb,hw⟩
  have si := z.infinity.1.2 _ io
  have vt := tree.2.2.2.1 _ hs _ ⟨_,si,hv⟩ vs
  have wt := tree.2.2.2.1 _ hu _ ⟨_,si,hw⟩ wu
  have e := (hy.2 _ io).2
  have g := (hh.2 _ (hy.2 _ io).1).2
  obtain rfl := pickUnique tree.1 hb vt wt bv bw
    (p _ _ _ hb vt bv vs _ _ e g) (q _ _ _ hb wt bw wu _ _ e g)
  have ii : M.mem i (M.succ i) := succMem.mpr (.inr rfl)
  apply ne
  rw [(val (graph m) ex).2,(val (graph k) ez).2,←restricted (graph m) (graph hv) vs ii,
    ←restricted (graph k) (graph hw) wu ii]

theorem updateStream (hy : M.Map y M.omega c) (hx : M.mem x c) (hi : M.mem i M.omega) :
    ∃ w, M.Map w M.omega c ∧ M.app w i = x ∧ ∀ j, M.mem j i → M.app w j = M.app y j := by
  let R := fun j t => (j = i ∧ t = x) ∨ (j ≠ i ∧ M.atPair y j t)
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  have ex (j) (hj : M.mem j M.omega) : ∃ t, M.mem t c ∧ R j t := by
    by_cases e : j = i
    · exact ⟨_,hx,.inl ⟨e,rfl⟩⟩
    exact ⟨_,(hy.2 _ hj).1,.inr ⟨e,(hy.2 _ hj).2⟩⟩
  have un (j) (_ : M.mem j M.omega) (p q) (_ : M.mem p c) (_ : M.mem q c)
      (l : R j p) (m : R j q) : p = q := by
    rcases l with ⟨ej,rfl⟩|⟨e,k⟩ <;> rcases m with ⟨ei,rfl⟩|⟨l,p⟩
    · rfl
    · exact (l ej).elim
    · exact (e ei).elim
    exact (val (graph hy) k).2.trans (val (graph hy) p).2.symm
  obtain ⟨w,hw,k⟩ := makeGraph dr ex un
  refine ⟨_,hw,((k _ hi).resolve_right (fun h => h.1 rfl)).2,fun j hj => ?_⟩
  exact (val (graph hy) ((k _ (omegaTrans M _ hi _ hj)).resolve_left fun h =>
    irreflexive _ (h.1 ▸ hj)).2).2

end IU611.L
