import CEFinger
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {I r c d J e lft : M.obj}
theorem omegaWell (M : Model.{u}) : Well M M.omega (elemOrder M M.omega) := by
  constructor
  · constructor
    · intro x hx u; exact IU311Internal.no_self M _ ((at_elem _ _ _).mp u).2.2
    · intro x y z hx hy hz u v
      exact (at_elem _ _ _).mpr ⟨hx,hz,IU823FO.trans (a:=⟨x,hx⟩) (b:=⟨y,hy⟩) (c:=⟨z,hz⟩)
        ((at_elem _ _ _).mp u).2.2 ((at_elem _ _ _).mp v).2.2⟩
    intro x y hx hy
    rcases total (M:=M) ⟨x,hx⟩ ⟨y,hy⟩ with (h|h)|h
    · exact .inr (.inl (congrArg N.v h))
    · exact .inl ((at_elem _ _ _).mpr ⟨hx,hy,h⟩)
    exact .inr (.inr ((at_elem _ _ _).mpr ⟨hy,hx,h⟩))
  intro b _ x hx
  obtain ⟨y,hy,g⟩ := M.foundation b (fun e => M.empty_spec x (e ▸ hx))
  exact ⟨y,hy,fun z h t => g z ((at_elem _ _ _).mp t).2.2 h⟩

def op (n : N M) (D C : M.obj) :=
  graph M (IU311Internal.Inputs M (plus n n).v) (compareMask n D C)

theorem op_at (n : N M) (D C : M.obj) (t : IU311Internal.Input M (plus n n).v x) :
    read M (op n D C) x = compareMask n D C x :=
  read_graph (by apply vcompare <;> pf) ((IU311Internal.mem_inputs _ _).mpr t)
theorem vop {n : Γ → N M} (hn : Num A n) (p : V A f) (q : V A g) :
    V A (fun t => op (n t) (f t) (g t)) := by
  unfold op; apply dgraph
  · unfold IU311Internal.Inputs IU311Internal.GraphBound IU311Internal.plusSet
    repeat' first | pstep | with_reducible apply IU311Internal.vCut | with_reducible apply IU311Internal.dInput
  apply vcompare <;> pf

def dim (b x : M.obj) := asN M (snd M (read M b x))
def key (b x : M.obj) := fst M (read M b x)
def widths (J b : M.obj) := graph M J fun x => (plus (dim b x) (dim b x)).v
def tables (J b d c : M.obj) := graph M J fun x =>
  op (dim b x) (read M d (key b x)) (read M c (key b x))
theorem widths_at (b : M.obj) (hj : M.mem x J) :
    read M (widths (M:=M) J b) x = (plus (dim b x) (dim b x)).v :=
  read_graph (by unfold dim; pf) hj
theorem tables_at (b d c : M.obj) (hj : M.mem x J) :
    read M (tables (M:=M) J b d c) x =
    op (dim b x) (read M d (key b x)) (read M c (key b x)) :=
  read_graph (by unfold dim key; apply vop <;> pf) hj

theorem family_311 (o : M.Ordinal J) (b d c : M.obj) :
    IU311Internal.Family M J (widths J b) (tables J b d c) M.Ordinal := by
  refine ⟨o,on_graph _ (by unfold dim; pf),on_graph _ (by unfold dim key; apply vop <;> pf),?_⟩
  intro j hj
  rw [widths_at _ hj,tables_at _ _ _ hj]
  refine ⟨(plus _ _).ok,on_graph _ (by apply vcompare <;> pf),?_⟩
  intro t ht
  rw [op_at _ _ _ ht]
  exact compare_ord _ _ _ _

theorem comparison (h : IU311Internal.Copy M e lft) (n : N M) (D C : M.obj)
    (g : ∀ t u, IU311Internal.Vector M (plus n n).v t → IU311Internal.Vector M (plus n n).v u →
      IU311Internal.Injects M (plus n n).v t → IU311Internal.Injects M (plus n n).v u →
      IU311Internal.EqualShape M (plus n n).v t u →
      read M (op n D C) (IU311Internal.act M e (plus n n).v t) =
        read M (op n D C) (IU311Internal.act M e (plus n n).v u)) :
    Stable e D C n := by
  intro x y p q a b u
  have X := (vector _ _).mpr p
  have Y := (vector _ _).mpr q
  have r := g x y X Y a b u
  rw [op_at _ _ _ (IU311Internal.act_input h X a),op_at _ _ _ (IU311Internal.act_input h Y b),act_eq,act_eq] at r
  exact r

theorem simultaneous (up : IU311Internal.Ordinal311 M) (W : Well M I r) (d c : M.obj) :
    ∃ e, Copy M e ∧ ∀ i, M.mem i I → ∀ n, Stable e (read M d i) (read M c i) n := by
  obtain ⟨J,g,o,_,onto⟩ := collapse (productWell W (omegaWell M))
  obtain ⟨e,f,H,T⟩ := up _ _ _ (family_311 o g d c)
  refine ⟨e,copy H,?_⟩
  intro i hi n
  obtain ⟨j,hj,E⟩ := onto _ ((at_prod _ _ _ _).mpr ⟨hi,n.ok⟩)
  apply comparison H
  have u := T j hj
  rw [widths_at _ hj,tables_at _ _ _ hj] at u
  unfold dim key at u
  rw [E,snd_ord,fst_ord,asN_v] at u
  exact u

end CE321.Bridge
