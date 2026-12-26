import IU311Carriers
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

/-- Slots and assigned points inhabit M. A partial mark is its graph,
so fixed slots need no chosen ordering. -/
def ArrayOn (M : Model.{u}) (d x : M.obj) :=
  On M d x ∧ ∀ i, M.mem i d → M.mem (read M x i) (Cantor M)
def Fits (M : Model.{u}) (d u x : M.obj) := ArrayOn M d x ∧ M.sub u x
def Mark (M : Model.{u}) (d u : M.obj) :=
  Small M u ∧ ∃ x, Fits M d u x

def Boards (M : Model.{u}) (d : M.obj) := cut M (GraphBound M d (Cantor M)) (ArrayOn M d)
def cylinder (M : Model.{u}) (a : M.obj) (n : N M) (x y : M.obj) :=
  ∀ j, M.mem j a → ∀ k : N M, k < n →
    (M.mem k.v (read M x j) ↔ M.mem k.v (read M y j))

def OpenRel (M : Model.{u}) (d u U : M.obj) :=
  ∀ x, Fits M d u x → M.mem x U → ∃ a, Small M a ∧ M.sub a d ∧
    ∃ n : N M, ∀ y, Fits M d u y → cylinder M a n x y → M.mem y U

def DenseRel (M : Model.{u}) (d u U : M.obj) :=
  ∀ x, Fits M d u x → ∀ a, Small M a → M.sub a d → ∀ n : N M,
    ∃ y, Fits M d u y ∧ cylinder M a n x y ∧ M.mem y U

def Tests (M : Model.{u}) (d u G : M.obj) :=
  On M M.omega G ∧ ∀ n : N M, OpenRel M d u (read M G n.v) ∧ DenseRel M d u (read M G n.v)

def Pass (M : Model.{u}) (G x : M.obj) := ∀ n : N M, M.mem x (read M G n.v)
def Residual (M : Model.{u}) (d u : M.obj) (P : M.obj → Prop) :=
  ∃ G, Tests M d u G ∧ ∀ x, Fits M d u x → Pass M G x → P x

variable {Γ : Type u} {A : Ctx M Γ} {a b c e f : Γ → M.obj} {n : Γ → N M}

theorem dArray (ha : V A a) (hb : V A b) :
    D A (fun s => ArrayOn M (a s) (b s)) := by unfold ArrayOn; obj311
theorem dFits (ha : V A a) (hb : V A b) (hc : V A c) :
    D A (fun s => Fits M (a s) (b s) (c s)) :=
  (dArray ha hc).and (dSub hb hc)
theorem dMark (ha : V A a) (hb : V A b) :
    D A (fun s => Mark M (a s) (b s)) := by unfold Mark Fits ArrayOn; obj311
theorem dCyl (ha : V A a) (hn : Num A n) (hb : V A b) (hc : V A c) :
    D A (fun s => cylinder M (a s) (n s) (b s) (c s)) := by unfold cylinder; obj311

syntax "sBoard" : tactic
macro_rules
  | `(tactic| sBoard) => `(tactic| first
    | with_reducible apply dArray | with_reducible apply dFits | with_reducible apply dMark
    | with_reducible apply dCyl | step311)
macro "board311" : tactic => `(tactic| repeat' sBoard)

theorem dOpen (ha : V A a) (hb : V A b) (hc : V A c) :
    D A (fun s => OpenRel M (a s) (b s) (c s)) := by unfold OpenRel; board311
theorem dDense (ha : V A a) (hb : V A b) (hc : V A c) :
    D A (fun s => DenseRel M (a s) (b s) (c s)) := by unfold DenseRel; board311
theorem dTests (ha : V A a) (hb : V A b) (hc : V A c) :
    D A (fun s => Tests M (a s) (b s) (c s)) := by
  unfold Tests
  repeat' first | with_reducible apply dDense | with_reducible apply dOpen | sBoard
theorem dPass (ha : V A a) (hb : V A b) :
    D A (fun s => Pass M (a s) (b s)) := by unfold Pass; board311

theorem dResidual {p : Γ → M.obj → Prop} (ha : V A a) (hb : V A b)
    (hd : D A.up (fun s => p s.1 s.2)) :
    D A (fun s => Residual M (a s) (b s) (p s)) := by
  unfold Residual
  apply D.ex
  apply D.and (dTests ha.up hb.up (V.last _))
  apply D.all
  apply D.imp (dFits ha.up.up hb.up.up (V.last _))
  apply D.imp (dPass (V.last _).up (V.last _))
  apply D.pull (B := A.up.up) (r := fun t => (t.1.1,t.2)) hd
  intro f hf
  rcases hf with rfl | ⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩

theorem mem_boards (d x : M.obj) : M.mem x (Boards M d) ↔ ArrayOn M d x := by
  rw [Boards, mem_cut _ (p := ArrayOn M d) (by board311)]
  exact ⟨And.right,fun h => ⟨graph_bound h.1 h.2,h⟩⟩

theorem Residual.mono {d u : M.obj} {P Q : M.obj → Prop}
    (h : Residual M d u P) (hsub : ∀ x, Fits M d u x → P x → Q x) :
    Residual M d u Q := by
  obtain ⟨G,hg,h⟩ := h
  exact ⟨G,hg,fun x hx hp => hsub _ hx (h _ hx hp)⟩

theorem empty_sub (a : M.obj) : M.sub M.empty a := fun i hi => (M.empty_spec i hi).elim

theorem vBoards (ha : V A a) : V A (fun s => Boards M (a s)) := by
  unfold Boards GraphBound plusSet
  board311

end IU311Internal
