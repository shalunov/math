import IU622Dense
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def addr (M : Model.{u}) (x : M.obj) (n : N M) := stack (val M x) n
def width (n : N M) := S (cap n 1)

theorem addr_s (x : M.obj) (n : N M) :
    addr M x (S n) = cp (val M x n) (addr M x n) := stack_s (fnVal M x) n

theorem addr_eq {x y : M.obj} (n : N M) :
    addr M x n = addr M y n ↔ ∀ i, i < n → val M x i = val M y i := by
  apply D.ind (r:=fun k => addr M x k = addr M y k ↔
    ∀ i, i < k → val M x i = val M y i) _ _ _ n
  · unfold addr stack; fx
  · have base (p : M.obj) : addr M p 0 = 0 :=
      iter_zero _ (by intro Γ A i j a b; exact ((FnV.fixed (fnVal M p)).call a).cp b)
    exact ⟨fun _ i e => (lt0 i e).elim, fun _ => (base _).trans (base _).symm⟩
  · intro k ih
    rw [addr_s,addr_s]
    constructor
    · intro h i hi
      rcases ltS.mp hi with rfl|t
      · exact (cp_inj h).1
      · exact ih.mp (cp_inj h).2 i t
    · intro h
      rw [h _ (next k),ih.mpr (fun i hi => h i (ltS.mpr (.inr hi)))]

theorem val_binary {x : M.obj} (h : (native M).Map x M.omega M.two) (n : N M) :
    bool (val M x n) = val M x n ∧ val M x n ≤ 1 := by
  have eq := (cantor_graph (realOf M x)).fun_eq
  rw [cantor_real h] at eq
  rw [eq]
  refine ⟨bit_bool _ _,?_⟩
  unfold bit
  split
  · exact refl _
  · exact zle _

theorem addr_bound {x : M.obj} (hx : (native M).Map x M.omega M.two) (n : N M) :
    addr M x n < width n := by
  apply ltS.mpr
  apply D.ind (r:=fun k => addr M x k ≤ cap k 1) _ _ _ n
  · unfold addr cap stack; fx
  · unfold addr cap stack
    rw [iter_zero _ (s:=fun i w => cp (val M x i) w) (by intro Γ A i j a b; exact (Num.val (V.const _) a).cp b),
        iter_zero _ (s:=fun _ w => cp 1 w) (by intro Γ A i j _ b; exact (Num.const _).cp b)]
    exact refl _
  · intro k ih
    rw [addr_s,cap_s]
    exact cp_mono (val_binary hx k).2 ih

def snoc (w b : N M) := tab (S (lo w)) (fun i => if i < lo w then look w i else b)
def seed (n T : N M) := tab (width n) (fun k => snoc (look T (hi k)) (lo k))
def growTree (W : M.obj) (n T : N M) :=
  refineLevel W (S n) (width (S n)) (seed (S n) T)
def tree (W : M.obj) := iter (refineLevel W 0 (width 0) 0) (growTree W)
def path (M : Model.{u}) (W x : M.obj) (n : N M) :=
  look (tree (M:=M) W n) (addr M x n)

theorem numSnoc (p : Num A i) (q : Num A j) : Num A (fun a => snoc (i a) (j a)) := by
  unfold snoc
  apply Num.tab
  · fw
  unfold FnV
  fw

theorem numWidth (p : Num A i) : Num A (fun a => width (i a)) := by
  unfold width cap stack; fx

theorem numSeed (hn : Num A i) (ht : Num A j) : Num A (fun a => seed (i a) (j a)) := by
  unfold seed
  apply Num.tab (numWidth hn)
  unfold FnV
  apply numSnoc <;> fw

theorem numGrow (h : V A f) (hn : Num A i) (ht : Num A j) :
    Num A (fun a => growTree (f a) (i a) (j a)) :=
  numRefine h hn.s (numWidth hn.s) (numSeed hn.s ht)

theorem numTree (h : V A f) (hn : Num A i) : Num A (fun a => tree (f a) (i a)) := by
  unfold tree
  apply Num.iter _ hn
  · apply numGrow <;> fo
  · apply numRefine <;> fo

theorem numPath (h : V A f) (x : V A g) (hn : Num A i) :
    Num A (fun a => path M (f a) (g a) (i a)) := by
  unfold path
  apply Num.look (numTree h hn)
  unfold addr stack
  fx

theorem growStep (W : M.obj) : Step (M:=M) (growTree W) := by
  intro Γ A i j u v
  exact numGrow (V.const _) u v

theorem tree_s (W : M.obj) (n : N M) :
    tree W (S n) = refineLevel W (S n) (width (S n)) (seed (S n) (tree W n)) :=
  iter_succ _ (growStep W) _

theorem tree_refined (W : M.obj) (n : N M) :
    ∃ T, tree W n = refineLevel W n (width n) T := by
  rcases casesN n with rfl|⟨k,rfl⟩
  · exact ⟨0,iter_zero _ (growStep W)⟩
  · exact ⟨_,tree_s _ _⟩

theorem seed_addr {x : M.obj} (hx : (native M).Map x M.omega M.two) (T : N M) (n : N M) :
    look (seed (S n) T) (addr M x (S n)) =
      snoc (look T (addr M x n)) (val M x n) := by
  have h : Inside (fun k => snoc (look T (hi k)) (lo k)) :=
    graph_exists (by apply numSnoc <;> fw)
  unfold seed
  rw [look_tab h (addr_bound hx _),addr_s,hi_cp,lo_cp]

theorem snoc_spec (w b : N M) :
    Pre w (snoc w b) ∧ lo (snoc w b) = S (lo w) ∧ look (snoc w b) (lo w) = b := by
  have h : Inside (fun i => if i < lo w then look w i else b) := graph_exists (by fw)
  unfold snoc
  rw [lo_tab]
  refine ⟨⟨by rw [lo_tab]; exact .inr (next _),?_⟩,rfl,?_⟩
  · intro i hi
    rw [look_tab h (ltS.mpr (.inr hi)),ite_eq_left hi]
  · rw [look_tab h (next _),ite_eq_right (ir _)]

theorem path_grow {W x : M.obj} (d : Dense (M:=M) W) (hx : (native M).Map x M.omega M.two)
    (n : N M) : Pre (snoc (path M W x n) (val M x n)) (path M W x (S n)) := by
  unfold path
  rw [tree_s]
  have h := (refined d (S n) (width (S n)) (seed (S n) (tree W n))).1 _ (addr_bound hx (S n))
  rw [seed_addr hx] at h
  exact h

theorem path_chain {W x : M.obj} (d : Dense (M:=M) W) (hx : (native M).Map x M.omega M.two) :
    Chain (path M W x) := by
  refine ⟨graph_exists (by apply numPath <;> fo),?_,?_⟩
  · intro n
    have h := (path_grow d hx n).1
    rw [(snoc_spec _ _).2.1] at h
    exact Sle.mp h
  · exact fun n => (snoc_spec _ _).1.trans (path_grow d hx n)

def branch (M : Model.{u}) (W x : M.obj) := tape (lim (path M W x))
def branchCode (M : Model.{u}) (W x : M.obj) := cantor (branch M W x)

theorem branch_v (h : V A f) (x : V A g) : V A (fun a => branchCode M (f a) (g a)) := by
  unfold branchCode cantor
  apply FnV.graph
  apply RV.bit
  apply FnV.tape
  unfold FnV lim
  apply Num.look
  · apply numPath <;> fo
  · fo

theorem branch_read {W x : M.obj} (d : Dense (M:=M) W) (hx : (native M).Map x M.omega M.two)
    {n i : N M} (hi : i < lo (path M W x n)) :
    bit (branch M W x) i = bool (look (path M W x n) i) := by
  have h : Inside (lim (path M W x)) := by
    apply graph_exists
    unfold lim
    apply Num.look
    · apply numPath <;> fo
    · fo
  exact (h.bit_tape i).trans (congrArg bool ((path_chain d hx).readout hi))

theorem split_bit {W x : M.obj} (d : Dense (M:=M) W) (hx : (native M).Map x M.omega M.two)
    (n : N M) : bit (branch M W x) (lo (path M W x n)) = val M x n := by
  have g := path_grow d hx n
  have h := snoc_spec (path M W x n) (val M x n)
  have l : lo (path M W x n) < lo (snoc (path M W x n) (val M x n)) := by
    rw [h.2.1]; exact next _
  rw [branch_read d hx (tll l g.1),← g.2 _ l,h.2.2,(val_binary hx n).1]

end IU622F
