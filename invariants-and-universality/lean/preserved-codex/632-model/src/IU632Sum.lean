import IU632Compare
import IU632Schroeder

/-! Internal disjoint sum, pure membership surjectivity threshold and
the ordinal coordinate of a witness. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Classical

def IsTheta (M : Model.{u}) (θ : M.obj) :=
  M.Ordinal θ ∧ θ ≠ M.empty ∧ ¬ Onto (M:=M) (cantor M) (fun x => M.mem x θ) ∧
  ∀ β, M.mem β θ → β ≠ M.empty → Onto (M:=M) (cantor M) (fun x => M.mem x β)

def InfiniteInitial (M : Model.{u}) (κ : M.obj) :=
  M.Ordinal κ ∧ (κ = M.omega ∨ M.mem M.omega κ) ∧
    ∀ β, M.mem β κ → ¬ Equinumerous M β κ

def leftTag (M : Model.{u}) (q : M.obj) := M.ordered M.empty q
def rightTag (M : Model.{u}) (α : M.obj) := M.ordered M.one α

theorem tags_ne (M : Model.{u}) (q α : M.obj) : leftTag M q ≠ rightTag M α := by
  intro e
  exact nz (M:=M) (N.ext (op_inj (M:=M) e).1.symm)

def tagged (M : Model.{u}) (A B : M.obj) := pick M.empty fun s =>
  ∀ z, M.mem z s ↔ (∃ x, M.mem x A ∧ z = leftTag M x) ∨
    (∃ y, M.mem y B ∧ z = rightTag M y)

theorem mem_tagged (M : Model.{u}) (A B z : M.obj) :
    M.mem z (tagged M A B) ↔ (∃ x, M.mem x A ∧ z = leftTag M x) ∨
      (∃ y, M.mem y B ∧ z = rightTag M y) := by
  obtain ⟨U,hU⟩ := IU823FO.replace A ((V.const M.empty).ord (V.root M))
  obtain ⟨T,hT⟩ := IU823FO.replace B ((V.const M.one).ord (V.root M))
  let X := M.sUnion (M.pair U T)
  have h (a) : M.mem a X ↔ (∃ x, M.mem x A ∧ a = leftTag M x) ∨
      (∃ y, M.mem y B ∧ a = rightTag M y) := by
    simp only [X,M.union_spec,M.pair_spec,or_and_right,exists_or,exists_eq_left,
      hU,hT,leftTag,rightTag]
  have e : tagged M A B = X := pick_spec h (fun s hs => M.ext _ _ fun i => (hs i).trans (h i).symm)
  rw [e]
  exact h z

def sumSet (M : Model.{u}) (κ : M.obj) := tagged M (quot M) κ

def project (M : Model.{u}) (κ z : M.obj) := pick M.empty fun α =>
  M.mem α κ ∧ z = rightTag M α

theorem project_right {κ α : M.obj} (h : M.mem α κ) :
    project M κ (rightTag M α) = α := by
  apply pick_spec (p:=fun b => M.mem b κ ∧ rightTag M α = rightTag M b) ⟨h,rfl⟩
  exact fun _ e => (op_inj (M:=M) e.2).2.symm

theorem project_left (M : Model.{u}) (κ q : M.obj) :
    project M κ (leftTag M q) = M.empty := by
  apply Eq.symm
  apply (pick_iff _ _ _).mpr
  exact .inr ⟨rfl,fun ⟨a,h,_⟩ => tags_ne M q a h.2⟩

theorem project_mem {κ : M.obj} (hk : M.mem M.empty κ) (z : M.obj) :
    M.mem (project M κ z) κ := by
  rcases (pick_iff M.empty (fun α => M.mem α κ ∧ z = rightTag M α) (project M κ z)).mp rfl
    with ⟨h,_⟩|⟨e,_⟩
  · exact h.1
  · rwa [e]

theorem v_project {Γ : Type u} {A : Ctx M Γ} {z : Γ → M.obj} (κ : M.obj) (h : V A z) :
    V A (fun a => project M κ (z a)) := by
  apply V.pick (r:=fun a α => M.mem α κ ∧ z a = rightTag M α) (V.const _)
  unfold rightTag
  fo

def entry (M : Model.{u}) (κ q r α : M.obj) :=
  if α = κ then leftTag M q else if α = M.succ κ then leftTag M r else rightTag M α

theorem v_entry {Γ : Type u} {A : Ctx M Γ} {q r α : Γ → M.obj}
    (κ : M.obj) (u : V A q) (v : V A r) (w : V A α) :
    V A (fun a => entry M κ (q a) (r a) (α a)) :=
  V.ite (w.eq (V.const κ)) ((V.const _).ord u)
    (V.ite (w.eq (V.const _)) ((V.const _).ord v) ((V.const _).ord w))

def slotSpec (n : N M) (κ t q r u : M.obj) :=
  ∀ p, M.mem p u ↔ ∃ i, M.mem i n.v ∧ p = M.ordered i (entry M κ q r (read M t i))

def fill (n : N M) (κ t q r : M.obj) := pick M.empty (slotSpec n κ t q r)

theorem fill_spec (n : N M) (κ t q r : M.obj) : slotSpec n κ t q r (fill n κ t q r) := by
  obtain ⟨u,h⟩ := IU823FO.replace n.v ((V.root M).ord
    (v_entry κ (V.const q) (V.const r) ((V.const t).rd (V.root M))))
  have e : fill n κ t q r = u := pick_spec (p:=slotSpec n κ t q r) h
    (fun z hz => M.ext _ _ fun i => (hz i).trans (h i).symm)
  rwa [e]

theorem v_fill {Γ : Type u} {A : Ctx M Γ} {t q r : Γ → M.obj} (n : N M) (κ : M.obj)
    (w : V A t) (a : V A q) (b : V A r) :
    V A (fun z => fill n κ (t z) (q z) (r z)) := by
  apply V.pick (r:=fun z => slotSpec n κ (t z) (q z) (r z)) (V.const _)
  unfold slotSpec
  repeat' first | with_reducible apply v_entry | fo1

def output (n : N M) (κ W t q r : M.obj) :=
  project M κ (read M W (fill n κ t q r))

theorem v_output {Γ : Type u} {A : Ctx M Γ} {t q r : Γ → M.obj} (n : N M) (κ W : M.obj)
    (w : V A t) (a : V A q) (b : V A r) :
    V A (fun z => output n κ W (t z) (q z) (r z)) :=
  v_project κ ((V.const W).rd (v_fill n κ w a b))

def InjTuple (M : Model.{u}) (n : N M) (A t : M.obj) :=
  graph M.mem t (fun i => M.mem i n.v) (fun z => M.mem z A) ∧
  ∀ i j, M.mem i n.v → M.mem j n.v → read M t i = read M t j → i = j

def Witness (M : Model.{u}) (n : N M) (A W : M.obj) :=
  graph M.mem W (InjTuple M n A) (fun z => M.mem z A) ∧
    ∀ S, full M.mem S A → ∀ z, M.mem z A →
      ∃ t, InjTuple M n S t ∧ app M.mem W t z

end InvariantsUniversality.Chapter6.InternalJ
