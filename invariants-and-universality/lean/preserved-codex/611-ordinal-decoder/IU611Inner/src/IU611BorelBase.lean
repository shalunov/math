import IU611OrdinalDescent

/-! Infinity-Borel codes as in the imported AD⁺ sentence. The alphabet
is an arbitrary ordinal. Each evaluation is an internal subset of nodes. -/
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

def CodeFor (M : Sets.{u}) (a d t l f n : M.obj) :=
  SyntaxTree M d t l f n ∧ ∀ x, Baire M x → ∃ v,
    Evaluation M d t l f n x v ∧ (M.mem M.empty v ↔ M.mem x a)

def BoundedCode (M : Sets.{u}) (a c : M.obj) := ∃ d t l f n,
  RealImage M c d ∧ CodeFor M a d t l f n

theorem D.child {d s t : α → M.obj} (hd : E.V d) (hs : E.V s) (ht : E.V t) :
    D E (fun x => Child M (d x) (s x) (t x)) := by
  refine D.congr (P:=fun x => M.sub (s x) (t x) ∧ ∃ i j, M.mem i M.omega ∧
    j = M.succ i ∧ M.Map (s x) i (d x) ∧ M.Map (t x) j (d x)) ?_ ?_
  · fo
  intro x
  exact ⟨fun ⟨p,i,_,h,rfl,m,k⟩ => ⟨p,i,h,m,k⟩,fun ⟨p,i,h,m,k⟩ => ⟨p,i,_,h,rfl,m,k⟩⟩

theorem D.treeEval {d t l f n x v : α → M.obj} (hd : E.V d) (ht : E.V t) (hl : E.V l)
    (hf : E.V f) (hn : E.V n) (hx : E.V x) (hv : E.V v) (g : ∀ i, GraphOn M (f i) (l i)) :
    D E (fun i => Evaluation M (d i) (t i) (l i) (f i) (n i) (x i) (v i)) := by
  refine ⟨F.evaluationClause, fun i => push (v i) (push (x i)
    (F.treeEnv M M.empty (d i) (t i) (l i) (f i) (n i))),?_,fun i => F.evaluationH (g i)⟩
  intro j
  rcases j with _|_|_|_|_|_|_|_|_|_|j <;> simp only [F.treeEnv,push] <;>
    first | assumption | apply Context.constant

theorem mapDom {u v : M.obj} (h : M.Map f a u) (k : M.Map f b v) : a = b :=
  subExt (fun _ hi => (val (graph k) (h.2 _ hi).2).1)
    (fun _ hi => (val (graph h) (k.2 _ hi).2).1)

theorem subDom {u v : M.obj} (h : M.Map f a u) (k : M.Map g b v) (sub : M.sub f g) :
    M.sub a b :=
  fun i hi => (val (graph k) (sub _ (h.2 _ hi).2 : M.atPair g i (M.app f i))).1

omit z in
theorem mapSub {u v : M.obj} (h : M.Map f a u) (k : M.Map g b v) (sub : M.sub a b)
    (e : ∀ i, M.mem i a → M.app f i = M.app g i) : M.sub f g := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := h.1 _ ht
  rw [e _ hi]
  exact (k.2 _ (sub _ hi)).2

theorem restrictMap (h : M.Map f a b) (sub : M.sub c a) :
    ∃ g, M.Map g c b ∧ M.sub g f := by
  obtain ⟨g,hg,k⟩ := restrictFn (graph h) sub
  refine ⟨g,⟨hg.1,fun i hi => ⟨?_,hg.2 _ hi⟩⟩,k⟩
  rw [restricted (graph h) hg k hi]
  exact (h.2 _ (sub _ hi)).1

theorem mapEmpty (M : Sets.{u}) [Z : ZF M] (d : M.obj) : M.Map M.empty M.empty d :=
  ⟨fun _ h => (Z.empty_spec _ h).elim,fun _ h => (Z.empty_spec _ h).elim⟩

theorem childLength (h : Child M d s t) (hs : M.Map s i d) : M.Map t (M.succ i) d := by
  obtain ⟨_,j,_,sj,tj⟩ := h
  rw [mapDom hs sj]
  exact tj

theorem childEq (h : Child M d s t) (k : Child M d s u)
    (hs : M.Map s i d) (eq : M.app t i = M.app u i) : t = u := by
  have ht := childLength h hs
  have hu := childLength k hs
  apply graphExt (graph ht) (graph hu)
  intro j hj
  rcases succMem.mp hj with l|rfl
  · exact (restricted (graph ht) (graph hs) h.1 l).symm.trans
      (restricted (graph hu) (graph hs) k.1 l)
  exact eq

end IU611.L
