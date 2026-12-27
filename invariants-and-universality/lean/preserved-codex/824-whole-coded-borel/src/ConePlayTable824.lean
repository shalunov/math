import ConePlayRead824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i : Γ → N M}
variable {s : Fn M} {side : Bool}

def reply (side : Bool) (s : Fn M) (x : Real M) :=
  if side then tape (runI s (bit x)) else tape (runII s (bit x))

theorem replyD (side : Bool) (hs : Inside s) (x : RV A a) :
    RV A (fun t => reply side s (a t)) := by
  cases side
  · exact (runIID hs x.bit).tape
  · exact (runID hs x.bit).tape

theorem reply_prefix (side : Bool) (hs : Inside s) {x y : Real M} {n : N M}
    (e : Agree x y (limit side n)) :
    bit (reply side s x) n = bit (reply side s y) n := by
  cases side
  · exact ((runII_in hs (bitIn x)).bit_tape n).trans
      ((congrArg IU823FO.bool (II_causal hs (bitIn x) (bitIn y) e)).trans
        ((runII_in hs (bitIn y)).bit_tape n).symm)
  · exact ((runI_in hs (bitIn x)).bit_tape n).trans
      ((congrArg IU823FO.bool (I_causal hs (bitIn x) (bitIn y) e)).trans
        ((runI_in hs (bitIn y)).bit_tape n).symm)

theorem limitD (side : Bool) (d : Num A i) : Num A (fun t => limit side (i t)) := by
  cases side
  · exact d.s
  · exact d

theorem limit_inj (side : Bool) {m n : N M} (e : limit side m = limit side n) : m = n := by
  cases side
  · change S m = S n at e
    simpa only [pred_s] using congrArg IU823FO.pred e
  · exact e

theorem table (side : Bool) (hs : Inside s) :
    ∃ y : Real M, ∀ (x : Real M) n, bit y (node x (limit side n)) = bit (reply side s x) n := by
  let P := fun i : N M => ∃ (x : Real M), ∃ n,
    i = node x (limit side n) ∧ bit (reply side s x) n = 1
  have d : D (base M) (fun z => P (asN M z)) := by
    apply D.exR
    apply D.exN
    let r := (RV.view (V.last (base M))).up
    let n := Num.norm (V.last (base M).up)
    exact ((Num.norm (V.root M)).up.up.eq (nodeD r (limitD side n))).and
      ((bitD (replyD side hs r) n).eq (Num.const _))
  obtain ⟨Y,v⟩ := sep M.omega d
  let y : Real M := ⟨Y,fun z t => ((v z).mp t).1⟩
  refine ⟨y,?_⟩
  intro x n
  have a : M.mem (node x (limit side n)).v y.v ↔ bit (reply side s x) n = 1 := by
    rw [show y.v = Y from rfl,v,asN_v,and_iff_right (node x (limit side n)).ok]
    refine ⟨?_,fun b => ⟨x,n,rfl,b⟩⟩
    rintro ⟨z,m,t,g⟩
    obtain ⟨l,p⟩ := node_inj _ _ _ _ t
    obtain rfl := limit_inj side l
    exact (reply_prefix side hs p).trans g
  unfold bit at *
  rw [a]
  split <;> simp [Ne.symm nz,nz] <;> assumption

variable (h : ZF M.toSets)
include h
theorem strategy_table (side : Bool) (hs : Inside s) :
    ∃ y : Real M, ∀ x : Real M,
      tle M.toSets (binary (reply side s x)) (binary (IU823FO.join y x)) := by
  obtain ⟨y,e⟩ := table side hs
  exact ⟨y,fun x => table_read h side x y _ (e x)⟩

theorem sufficient (side : Bool) (hs : Inside s) {x : Real M}
    (v : tle M.toSets (binary (reply side s x)) (binary x)) :
    equivalent M.toSets (binary x) (binary (combined (opponentRun side hs x))) := by
  refine ⟨opponentRun_computes h side hs x,?_⟩
  have rx := bit_graph_real h x
  obtain ⟨D,d,w⟩ := binary_weave h (tape (opponentRun side hs x).1.val) (tape (opponentRun side hs x).2.val)
  apply weave_least h d w rx
  · cases side
    · change tle M.toSets (binary (tape (bit x))) (binary x)
      rw [tape_id]
      exact tle_refl h rx
    · exact v
  · cases side
    · exact v
    · change tle M.toSets (binary (tape (bit x))) (binary x)
      rw [tape_id]
      exact tle_refl h rx
end Brief824.Degree.ConeMachine
