import CEQuotient
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- Every internally finite set is covered by a bounded part of a sequence
in M. The bound and the sequence are obtained together, by finite induction. -/
def Cover (M : Model.{u}) (A : M.obj) :=
  ∃ L, ∃ n : N M, ∀ x, M.mem x A → ∃ i : N M, i < n ∧ read M L i.v = x
theorem Small.cover (s : Small M a) : Cover M a := by
  apply inductionSet (p:=Cover M) _ s _ _
  · unfold Cover; qo
  · exact ⟨M.empty,0,fun _ h => (M.empty_spec _ h).elim⟩
  intro b x _ _ ih
  obtain ⟨L,n,h⟩ := ih
  let p := fun i => if i = n.v then x else read M L i
  have d : V (base M) p := by unfold p; qo
  refine ⟨graph M M.omega p,S n,fun z hz => ?_⟩
  rcases (mem_add _ _ _).mp hz with w|rfl
  · obtain ⟨i,t,rfl⟩ := h _ w
    refine ⟨i,ltS.mpr (.inr t),?_⟩
    rw [read_graph d i.ok]
    exact ite_eq_right fun e => ne_of_lt t (N.ext e)
  · exact ⟨n,next n,(read_graph d n.ok).trans (ite_eq_left rfl)⟩

def singletonReal (i : N M) := M.pair i.v i.v
theorem single_real (i : N M) : M.sub (singletonReal i) M.omega := by
  intro t ht
  rcases (M.pair_spec _ _ _).mp ht with rfl|rfl <;> exact i.ok
theorem single_inj {i j : N M} (e : singletonReal i = singletonReal j) : i = j :=
  N.ext ((pair_test (M:=M) e).elim id id)
def Supply (M : Model.{u}) (D L x r : M.obj) :=
  M.mem x D ∧ ∃ i k : N M, read M L i.v = x ∧ r = singletonReal (cp i k)
theorem disjoint {r D L : M.obj} (u : Supply M D L x r) (v : Supply M D L y r) : x = y := by
  obtain ⟨_,i,k,e,rfl⟩ := u
  obtain ⟨_,j,l,h,t⟩ := v
  obtain ⟨rfl,_⟩ := cp_inj (single_inj t)
  exact e.symm.trans h
theorem dsingle {i : Γ → N M} (e : Num A i) : V A (fun t => singletonReal (i t)) :=
  e.v.pair e.v
theorem dsupply (a : V A f) (b : V A g) (c : V A h) (d : V A k) :
    D A (fun t => Supply M (f t) (g t) (h t) (k t)) := by
  unfold Supply singletonReal; qo

/-- A blank is the non-real ω. An infinite row contains an injective
model graph on ω. The enumeration and the injection are model sets. -/
def Listed (M : Model.{u}) (a : M.obj) :=
  M.sub a (M.power M.omega) ∧ ∃ L, ∀ x, M.mem x a ↔
    M.sub x M.omega ∧ ∃ i : N M, read M L i.v = x
def Endless (M : Model.{u}) (a : M.obj) :=
  ∃ L, (∀ i : N M, M.mem (read M L i.v) a) ∧
    ∀ i j : N M, read M L i.v = read M L j.v → i = j
def Tuple (M : Model.{u}) (n w : M.obj) :=
  w = graph M n (read M w) ∧ ∀ i, M.mem i n → Listed M (read M w i)
def col (M : Model.{u}) (n w r : M.obj) := cut M n fun i => M.mem r (read M w i)
theorem mem_col (n w r i : M.obj) :
    M.mem i (col M n w r) ↔ M.mem i n ∧ M.mem r (read M w i) :=
  mem_cut _ (p:=fun i => M.mem r (read M w i)) (by qo) _
theorem dcol (p : V A f) (q : V A g) (r : V A h) :
    V A (fun i => col M (f i) (g i) (h i)) := by unfold col; qo
theorem dtuple (p : V A f) (q : V A g) :
    D A (fun i => Tuple M (f i) (g i)) := by unfold Tuple Listed; qo
syntax "sstep" : tactic
macro_rules
  | `(tactic| sstep) => `(tactic| first
    | qstep | with_reducible apply dsingle | with_reducible apply dsupply
    | with_reducible apply dcol | with_reducible apply dtuple)
macro "so" : tactic => `(tactic| repeat' sstep)

theorem real_blank (M : Model.{u}) : ¬ M.sub (M.pair M.omega M.omega) M.omega := by
  intro h
  have e := h _ ((M.pair_spec _ _ _).mpr (.inl rfl))
  exact ir (M:=M) ⟨M.omega,e⟩ e

def row (M : Model.{u}) (D L : M.obj) (p : M.obj → M.obj) (i : M.obj) :=
  cut M (M.power M.omega) fun r => ∃ x, Supply M D L x r ∧ M.mem i (p x)
variable {P : M.obj → M.obj} {B L : M.obj}
def Definable (M : Model.{u}) (p : M.obj → M.obj) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj}, V A f → V A (fun t => p (f t))
theorem drow (d : Definable M P) (b : V A f) (j : V A g) (u : V A h) :
    V A (fun t => row M (f t) (g t) P (h t)) := by
  unfold row; apply dcut; · so
  apply D.ex; apply D.and; · so
  apply V.mem; · so
  exact d (V.last _)
theorem mem_row (d : Definable M P) (B L i r : M.obj) :
    M.mem r (row M B L P i) ↔ ∃ x, Supply M B L x r ∧ M.mem i (P x) := by
  have e : D (base M) (fun r => ∃ x, Supply M B L x r ∧ M.mem i (P x)) := by
    apply D.ex; apply D.and; · so
    apply V.mem; · so
    exact d (V.last _)
  rw [row,mem_cut _ e]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,⟨_,_,_,_,rfl⟩,_⟩ := h
  exact (M.power_spec _ _).mpr (single_real _)

theorem row_listed (d : Definable M P) (B L i : M.obj) : Listed M (row M B L P i) := by
  let p := fun u => if M.mem (singletonReal (asN M u)) (row M B L P i)
    then singletonReal (asN M u) else M.pair M.omega M.omega
  have e : V (base M) p := by unfold p; so
  refine ⟨fun r h => ?_,graph M M.omega p,fun r => ⟨?_,?_⟩⟩
  · obtain ⟨_,⟨_,_,_,_,rfl⟩,_⟩ := (mem_row d _ _ _ _).mp h
    exact (M.power_spec _ _).mpr (single_real _)
  · intro h
    obtain ⟨_,⟨_,j,k,_,rfl⟩,_⟩ := (mem_row d _ _ _ _).mp h
    refine ⟨single_real _,cp j k,?_⟩
    rw [read_graph e (N.ok _)]
    simp only [p,asN_v,ite_eq_left h]
  · rintro ⟨hr,j,rfl⟩
    rw [read_graph e j.ok] at hr ⊢
    unfold p at hr ⊢
    split
    · assumption
    next h => rw [ite_eq_right h] at hr; exact (real_blank M hr).elim

theorem row_endless (d : Definable M P) {i : M.obj} {j : N M}
    (h : M.mem (read M L j.v) B) (e : M.mem i (P (read M L j.v))) :
    Endless M (row M B L P i) := by
  let p := fun u => singletonReal (cp j (asN M u))
  have k : V (base M) p := by unfold p; so
  have w (n : N M) : read M (graph M M.omega p) n.v = singletonReal (cp j n) := by
    rw [read_graph k n.ok]; simp only [p,asN_v]
  refine ⟨graph M M.omega p,fun n => ?_,fun a b t => ?_⟩
  · rw [w]
    exact (mem_row d _ _ _ _).mpr ⟨_,⟨h,j,n,rfl,rfl⟩,e⟩
  · rw [w,w] at t
    exact (cp_inj (single_inj t)).2

theorem graph_canon (a : M.obj) {p : M.obj → M.obj} (d : V (base M) p) :
    graph M a p = graph M a (read M (graph M a p)) := by
  let q := read M (graph M a p)
  have e : V (base M) q := by unfold q; qo
  apply M.ext; intro z
  unfold graph
  change M.mem z (img M a (fun x => M.ordered x (p x))) ↔
    M.mem z (img M a (fun x => M.ordered x (q x)))
  rw [mem_img _ ((V.root M).ord d),mem_img _ ((V.root M).ord e)]
  exact exists_congr fun x => and_congr_right fun hx => by
    rw [show q x = p x from read_graph d hx]

end CE321
