import IU891SameOutcome

/-! Prefixes of the internally finite ordered product. Every coordinate
keeps its original index. All graphs are sets of the same membership model. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4400

theorem backwards {n : N M} {r : N M → Prop}
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → D A (fun a => r (i a)))
    (last : r n) (step : ∀ i, i < n → r (S i) → r i) {k : N M} (h : k ≤ n) : r k := by
  apply Classical.byContradiction
  intro neg
  have bad : ∀ i, k ≤ i → i ≤ n → ¬ r i := by
    intro i
    apply D.ind (r:=fun j => k ≤ j → j ≤ n → ¬ r j) _ _ _ i
    · apply D.imp
      · fo
      apply D.imp
      · fo
      exact (d (Num.norm (V.root _))).neg
    · intro a _
      rwa [← anti a (zle k)]
    · intro j ih a b t
      rcases a with e|l
      · exact neg (e.symm ▸ t)
      · exact ih (ltS.mp l) (le_of_lt (Sle.mp b)) (step _ (Sle.mp b) t)
  exact bad n h (refl _) last

theorem bigD {f : Γ → M.obj} {p : Γ → M.obj → Prop}
    (u : V A f) (d : D A.up (fun a => p a.1 a.2)) :
    D A (fun a => Big M (f a) (p a)) := by
  unfold Big
  apply D.ex
  apply D.and ((V.last _).mem u.up)
  apply D.all
  apply D.imp ((V.last _).mem (V.last _).up)
  apply D.pull (r:=fun a : (Γ × M.obj) × M.obj => (a.1.1,a.2)) d
  intro t ht
  rcases ht with rfl|⟨x,hx,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩

theorem big_const {X U : M.obj} (u : Ultra M X U) {p : Prop} :
    Big M U (fun _ => p) ↔ p :=
  ⟨fun k => let ⟨_,_,a⟩ := u.witness k; a,fun a => u.all (fun _ _ => a)⟩

theorem oldUltra {X U : M.obj} (u : Ultra M X U) : ultra M X U := by
  refine ⟨fun _ h => (M.power_spec _ _).mpr (u.sub h),u.top,u.bot,
    fun _ _ a b c => u.up a c b,?_,?_⟩
  · intro a b ha hb
    exact u.2.2.2.1 a b _ ha hb
      (fun _ e => u.sub ha _ ((mem_cut a ((V.root M).mem (V.const b)) _).mp e).1)
      (fun _ h k => (mem_cut a ((V.root M).mem (V.const b)) _).mpr ⟨h,k⟩)
  intro a sa
  rcases u.2.2.2.2 a sa with k|⟨b,h,g⟩
  · exact .inl k
  · have d := ((V.root M).mem (V.const a)).neg
    exact .inr (u.up h (fun _ e => ((mem_cut X d _).mp e).1)
      (fun _ e => (mem_cut X d _).mpr ⟨u.sub h _ e,g _ e⟩))

/-- A factor table consists of internal graphs for the domains and laws.
The bound just encloses the union of the domains used in this word. -/
structure Table (M : Model.{u}) where
  domains : M.obj
  laws : M.obj
  cap : M.obj

variable (w : Table M)
def space (i : N M) := read M w.domains i.v
def law (i : N M) := read M w.laws i.v
def Valid (n : N M) := ∀ i, i < n →
  M.sub (space w i) w.cap ∧ Ultra M (space w i) (law w i)

def At (n : N M) (x : M.obj) :=
  Maps M n.v w.cap x ∧ ∀ i, i < n → M.mem (read M x i.v) (space w i)

def tuples (n : N M) :=
  IU881.cut M (M.power (cross M n.v w.cap)) (At w n)

theorem atD {i : Γ → N M} {x : Γ → M.obj} (a : Num A i) (b : V A x) :
    D A (fun t => At w (i t) (x t)) := by
  unfold At Maps space
  fo

theorem tuplesV {i : Γ → N M} (a : Num A i) :
    V A (fun t => tuples w (i t)) := by
  apply vcut
  · unfold cross
    apply vpow; apply vcut
    all_goals sets881
  exact atD w a.up (V.last _)

theorem mem_tuples (n : N M) (x : M.obj) : M.mem x (tuples w n) ↔ At w n x := by
  rw [tuples,mem_cut _ (atD w (Num.const _) (V.root _))]
  refine ⟨And.right,fun h => ⟨(M.power_spec _ _).mpr ?_,h⟩⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := (h.1.1 _).mp ht
  exact in_cross hi (h.1.2 _ hi)

def trunc (n : N M) (p : M.obj) := graphOn M n.v (read M p)
def snoc (n : N M) (p x : M.obj) :=
  graphOn M (S n).v (fun k => if k = n.v then x else read M p k)

theorem truncV {i : Γ → N M} {x : Γ → M.obj} (a : Num A i) (b : V A x) :
    V A (fun t => trunc (i t) (x t)) := vgraph a.v (b.up.rd (V.last _))

theorem snocV {i : Γ → N M} {x y : Γ → M.obj}
    (a : Num A i) (b : V A x) (c : V A y) :
    V A (fun t => snoc (i t) (x t) (y t)) :=
  vgraph a.s.v (V.ite ((V.last _).eq a.up.v) c.up (b.up.rd (V.last _)))

theorem trunc_read (p : M.obj) {i n : N M} (hi : i < n) :
    read M (trunc n p) i.v = read M p i.v :=
  rd_graph ((V.const _).rd (V.root M)) hi

theorem snoc_read (p x : M.obj) {i n : N M} (hi : i < n) :
    read M (snoc n p x) i.v = read M p i.v := by
  unfold snoc
  rw [rd_graph (V.ite ((V.root M).eq (V.const _)) (V.const _)
    ((V.const _).rd (V.root M))) (ltS.mpr (le_of_lt hi)),ite_eq_right]
  exact fun e => ne_of_lt hi (N.ext e)

theorem snoc_last (n : N M) (p x : M.obj) : read M (snoc n p x) n.v = x := by
  unfold snoc
  rw [rd_graph (V.ite ((V.root M).eq (V.const _)) (V.const _)
    ((V.const _).rd (V.root M))) (next n),ite_eq_left rfl]

theorem tup_ext {n : N M} {x y : M.obj} (a : At w n x) (b : At w n y)
    (e : ∀ i, i < n → read M x i.v = read M y i.v) : x = y := by
  apply maps_ext a.1 b.1
  intro j hj
  exact e ⟨j,Slots.nat_sub n _ hj⟩ hj

theorem empty_at : At w 0 M.empty := by
  exact ⟨⟨fun t => ⟨fun h => (M.empty_spec _ h).elim,
    fun ⟨_,h,_⟩ => (M.empty_spec _ h).elim⟩,fun _ h => (M.empty_spec _ h).elim⟩,
    fun _ h => (lt0 _ h).elim⟩

theorem truncate {k n : N M} {p : M.obj} (a : At w n p) (le : k ≤ n) :
    At w k (trunc k p) := by
  refine ⟨maps_graph ((V.const _).rd (V.root M)) ?_,fun i hi => ?_⟩
  · intro j hj
    let i : N M := ⟨j,Slots.nat_sub k _ hj⟩
    exact a.1.2 _ (tll (show i < k from hj) le)
  rw [trunc_read _ hi]
  exact a.2 _ (tll hi le)

theorem extend {n : N M} {p x : M.obj} (a : At w n p)
    (sub : M.sub (space w n) w.cap) (hx : M.mem x (space w n)) :
    At w (S n) (snoc n p x) := by
  refine ⟨maps_graph (V.ite ((V.root M).eq (V.const _)) (V.const _)
    ((V.const _).rd (V.root M))) ?_,fun i hi => ?_⟩
  · intro j hj
    split
    · exact sub _ hx
    · exact a.1.2 _ ((tag_mem (M:=M)).mp hj |>.resolve_right (by assumption))
  rcases ltS.mp hi with rfl|h
  · rwa [snoc_last]
  rw [snoc_read _ _ h]
  exact a.2 _ h

end IU891.Ordered
