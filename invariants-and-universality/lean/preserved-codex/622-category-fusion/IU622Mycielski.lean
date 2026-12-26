import IU622Embedding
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

def source (M : Model.{u}) (C W t : M.obj) (i : N M) :=
  decode M C W (read M t i.v)

def position (M : Model.{u}) (C W t : M.obj) (n i : N M) :=
  addr M (source M C W t i) n

theorem source_v {a : Γ → M.obj} (c : V A f) (w : V A g) (t : V A a) (p : Num A i) :
    V A (fun v => source M (f v) (g v) (a v) (i v)) :=
  decode_v c w (t.rd p.v)

theorem position_num {a : Γ → M.obj} (c : V A f) (w : V A g) (t : V A a)
    (p : Num A i) (q : Num A j) :
    Num A (fun v => position M (f v) (g v) (a v) (i v) (j v)) := by
  unfold position addr stack
  repeat' first | with_reducible apply source_v | fo4

theorem position_down {C W t : M.obj} {i j n k : N M} (le : n ≤ k)
    (h : position M C W t k i = position M C W t k j) :
    position M C W t n i = position M C W t n j :=
  (addr_eq _).mpr fun _ hl => (addr_eq _).mp h _ (tll hl le)

theorem separated {C W P t : M.obj} (hc : CantorDomain M C) (d : Dense (M:=M) W)
    (im : ∀ y, M.mem y P ↔ ∃ x, M.mem x C ∧ y = branchCode M W x)
    {m : N M} (ht : (native M).Map t m.v P) (inj : (native M).InjOn t m.v) :
    ∃ n : N M, ∀ i, i < m → ∀ k, k < m →
      position M C W t n i = position M C W t n k → i = k := by
  apply uniform (P:=fun i n => ∀ k, k < m →
    position M C W t n i = position M C W t n k → i = k)
  · repeat' first | with_reducible apply position_num | fo1
  · exact fun _ _ _ le h k hk eq => h k hk (position_down le eq)
  intro i hi
  apply uniform (P:=fun k n => position M C W t n i = position M C W t n k → i = k)
  · repeat' first | with_reducible apply position_num | fo1
  · exact fun _ _ _ le h eq => h (position_down le eq)
  intro k hk
  apply Classical.byContradiction
  intro h
  have all : ∀ n, position M C W t n i = position M C W t n k :=
    fun n => Classical.byContradiction fun q => h ⟨n,fun e => (q e).elim⟩
  have a := decode_eq hc d ((im _).mp (ht.2 i.v hi).1)
  have b := decode_eq hc d ((im _).mp (ht.2 k.v hk).1)
  have eq : source M C W t i = source M C W t k :=
    val_ext ((hc _).mp a.1) ((hc _).mp b.1) (fun j => (addr_eq _).mp (all _) j (next j))
  have e : read M t i.v = read M t k.v :=
    a.2.trans ((congrArg (branchCode M W) eq).trans b.2.symm)
  exact h ⟨0,fun _ => N.ext (inj _ _ hi hk e)⟩

/-- A box imposes finitely many bit constraints on each internal real. -/
def Fits (M : Model.{u}) (x : M.obj) (w : N M) :=
  ∀ k, k < lo w → val M x k = bool (look w k)

def BoxHit (M : Model.{u}) (t : M.obj) (m w : N M) :=
  ∀ i, i < S m → Fits M (read M t i.v) (look w i)

def Generic (M : Model.{u}) (W P : M.obj) :=
  ∀ (m j : N M) (t : M.obj), (native M).Map t (S m).v P → (native M).InjOn t (S m).v →
    ∃ w, Cell W m j w ∧ BoxHit M t m w

/-- Internal finite-arity Mycielski. A single embedding works for the whole
coded table of dense opens. m = 0 is a unary test. -/
theorem mycielski {C W : M.obj} (hc : CantorDomain M C) (d : Dense (M:=M) W) :
    ∃ P, IU622.CantorCopy (native M) C P ∧ Generic M W P := by
  obtain ⟨P,hP,im⟩ := image_copy hc d
  refine ⟨P,hP,?_⟩
  intro m j t ht inj
  obtain ⟨u,h⟩ := separated hc d im ht inj
  let n := plus (plus m j) u
  have mn : m ≤ n := ll (leP _ _) (leP _ _)
  have jn : j ≤ n := ll (leQ _ _) (leP _ _)
  have un : u ≤ n := leQ _ _
  have dec (i : N M) (e : i < S m) :
      M.mem (source M C W t i) C ∧ read M t i.v = branchCode M W (source M C W t i) :=
    decode_eq hc d ((im _).mp (ht.2 _ e).1)
  have ins : Inside (position M C W t n) := graph_exists (by apply position_num <;> fo)
  obtain ⟨T,eq⟩ := tree_refined W n
  obtain ⟨w,v,p⟩ := registered d (b:=width n) (T:=T) mn jn ins
    (fun i hi => addr_bound ((hc _).mp (dec i hi).1) _)
    (fun i k hi hk e => h i hi k hk (position_down un e))
  rw [← eq] at p
  refine ⟨w,v,?_⟩
  intro i hi k hk
  have g : Pre (look w i) (path M W (source M C W t i) n) := p _ hi
  rw [(dec i hi).2,branchCode,(cantor_graph _).fun_eq,
      branch_read d ((hc _).mp (dec i hi).1) (tll hk g.1),← g.2 _ hk]

end IU622F
