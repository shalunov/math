import IU13BMountPatternLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Frame.Uniform IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Pattern
set_option maxHeartbeats 37000000
set_option maxRecDepth 16000
variable {V : ZFCModel.{0}} {P Raw k X F N Var Global : V.obj}
variable {T T' : V.obj → V.obj → V.obj → Prop} {D D' : V.obj → Prop}

inductive Term (V : ZFCModel.{0}) where
  | index (i : V.obj)
  | label (h : V.obj → V.obj)

def Term.up : Term V → Term V
  | .index i => .index (V.succ i)
  | .label h => .label h

def Term.val (r g : V.obj) : Term V → V.obj
  | .index i => V.app g i
  | .label h => h r

def Term.good (Var N Global d : V.obj) : Term V → Prop
  | .index i => V.mem i d
  | .label h => Addr V Var N Global (fun r _ => h r) (fun _ => False)

theorem operand (s : Stock V P Raw k X F N Var Global) {d : V.obj} (dw : V.mem d V.omega)
    {t : Term V} (ok : t.good Var N Global d) :
    Addr V Var N Global (fun r g => t.val r g) (fun j => V.mem j d) := by
  cases t with
  | index i =>
    obtain ⟨t,tw,r,f⟩ := slot s (V.omega_ord.1 _ dw i ok)
    exact ⟨t,tw,r,fun j jw h => (f j jw h).symm ▸ (show V.mem i d from ok)⟩
  | label h =>
    obtain ⟨t,tw,r,f⟩ := (show Addr V Var N Global (fun r _ => h r) (fun _ => False) from ok)
    exact ⟨t,tw,r,fun j jw h => (f j jw h).elim⟩
theorem interpret (R : Stock V P Raw k X F N Var Global)
    (φ : Formula) {d : V.obj} (dw : V.mem d V.omega)
    (r : Nat → Term V) (ok : ∀ i, (r i).good Var N Global d) :
    Single V Raw k X F N
      (fun m U g => sharpClassSat V.mem (fun y => V.mem y U) (fun i => (r i).val m g) φ)
      (fun j => V.mem j d) := by
  induction φ generalizing d r with
  | eq i j =>
    exact (atomic R (operand R dw (ok i)) (operand R dw (ok j)) true).change
      (fun _ _ _ _ _ _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
  | mem i j =>
    exact (atomic R (operand R dw (ok i)) (operand R dw (ok j)) false).change
      (fun _ _ _ _ _ _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
  | bot => exact (falsity R).change (fun _ _ _ _ _ _ _ => Iff.rfl) (fun _ _ h => h.elim)
  | imp a b ia ib =>
    exact (implies R (ia dw r ok) (ib dw r ok)).change
      (fun _ _ _ _ _ _ _ => Iff.rfl) (fun _ _ h => h.elim id id)
  | all p ih =>
    let s := push (Term.index (V:=V) V.empty) (fun i => (r i).up)
    have sok : ∀ i, (s i).good Var N Global (V.succ d) := by
      rintro (_|i)
      · change V.mem V.empty (V.succ d)
        rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 dw with eq|lt|gt
        · exact (V.mem_succ _ _).mpr (.inr eq)
        · exact succ_sub _ _ _ lt
        · exact (V.laws.empty_spec _ gt).elim
      change (r i).up.good Var N Global (V.succ d)
      have o := ok i
      cases e : r i with
      | label x =>
        rw [e] at o
        exact o
      | index j =>
        rw [e] at o
        exact succ_lt dw o
    refine quantify R (ih (V.laws.infinity.1.2 _ dw) s sok)
      (fun m U g x => sharpClassSat V.mem (fun y => V.mem y U)
        (push x (fun i => (r i).val m g)) p) ?_ (fun _ _ h => pred_lt dw h)
    intro U S us m mn g gm x xu f fm sh
    have eq : (fun i => (s i).val m f) = push x (fun i => (r i).val m g) := by
      funext i
      cases i with
      | zero => exact map_at fm sh.1
      | succ i =>
        change (r i).up.val m f = (r i).val m g
        have o := ok i
        cases e : r i with
        | label x => rfl
        | index j =>
          rw [e] at o
          exact map_at fm (sh.2 j (V.omega_ord.1 _ dw _ o))
    rw [eq]


end Arena.Policies.NodeCode.Pattern
end IU13B1.Neeman
