import IU222Language
import J821Final
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}

/-- The array index can be any object with an internal injection into omega. -/
def Numbered (M : Model.{u}) (I e : M.obj) :=
  (∀ i, M.mem i I → M.mem (read M e i) M.omega) ∧
  ∀ i j, M.mem i I → M.mem j I → read M e i = read M e j → i = j

def serial (M : Model.{u}) (e i : M.obj) := asN M (read M e i)

theorem serial_read (h : Numbered M I e) {z : M.obj} (hz : M.mem z I) :
    (serial M e z).v = read M e z := by
  unfold serial asN
  rw [dite_eq_left (h.1 z hz)]

theorem serial_unique (h : Numbered M I e) {z w : M.obj}
    (hz : M.mem z I) (hw : M.mem w I) (q : serial M e z = serial M e w) : z = w :=
  h.2 _ _ hz hw ((serial_read h hz).symm.trans ((congrArg N.v q).trans (serial_read h hw)))

theorem finite_preimage (h : Numbered M I e) (n : N M) :
    ∃ H : M.obj, M.sub H I ∧ FiniteIn M H ∧
      ∀ z, M.mem z H ↔ M.mem z I ∧ serial M e z < n := by
  obtain ⟨B,hB⟩ := sep I (p:=fun z => serial M e z < n) (by unfold serial; fo)
  refine ⟨B,fun z hz => ((hB _).mp hz).1,?_,hB⟩
  by_cases ne : ∃ z, M.mem z B
  · obtain ⟨w,hw⟩ := ne
    let R (i : N M) (z : M.obj) := M.mem z B ∧ serial M e z = i
    let get (i : N M) := pick w (R i)
    obtain ⟨u,hu⟩ := seq_exists M (f:=get) (by
      apply V.pick (r:=fun t => R (asN M t)) (V.const _)
      unfold R serial
      fo)
    refine ⟨n,u,fun z => ⟨fun hz => ?_,?_⟩⟩
    · obtain ⟨hz',lt⟩ := (hB z).mp hz
      refine ⟨_,lt,(hu _).trans ?_⟩
      exact pick_spec (p:=R (serial M e z)) ⟨hz,rfl⟩ fun _ q =>
        serial_unique h ((hB _).mp q.1).1 hz' q.2
    · rintro ⟨j,_,rfl⟩
      rw [hu]
      rcases (pick_iff w (R j) (get j)).mp rfl with ⟨q,_⟩|⟨q,_⟩
      · exact q.1
      · rwa [q]
  · exact ⟨0,M.empty,fun z => ⟨fun hz => (ne ⟨z,hz⟩).elim,
      fun ⟨_,lt,_⟩ => (lt0 _ lt).elim⟩⟩

/-- Independent bits for all sites of a row, from a single fair tape. -/
def stripe (r : Real M) (i : N M) := tape (fun j => bit r (cp i j))

theorem stripeD (r : RV A x) (u : Num A i) :
    RV A (fun t => stripe (x t) (i t)) :=
  FnV.tape (t:=fun t j => bit (x t) (cp (i t) j))
    (bitD r.up (u.up.cp (Num.norm (V.last _))))

theorem stripe_bit (r : Real M) (i j : N M) :
    bit (stripe r i) j = bit r (cp i j) := by
  have h : Inside (fun j => bit r (cp i j)) := graph_exists (by jl)
  exact (h.bit_tape _).trans (bit_bool _ _)

def sample (I e : M.obj) (r : Real M) :=
  rowsOf M I (fun z => stripe r (serial M e z))

theorem sampleD (r : RV A x) (I e : M.obj) :
    V A (fun t => sample I e (x t)) := by
  apply V.pick (r:=fun t => ArrayOf M I (fun z => (stripe (x t) (serial M e z)).v))
    (V.const _)
  unfold ArrayOf serial
  repeat' first | with_reducible apply stripeD | jl1
  exact r.up.up.up

theorem sample_rows (I e : M.obj) (r : Real M) : Rows M I (sample I e r) :=
  rows_rowsOf (stripeD (RV.const r) (Num.norm ((V.const _).rd (V.root _))))

theorem sample_at {z : M.obj} (hz : M.mem z I) (e : M.obj) (r : Real M) :
    IU222FO.row M (sample I e r) z = stripe r (serial M e z) :=
  row_rowsOf (stripeD (RV.const r) (Num.norm ((V.const _).rd (V.root _)))) hz

def degrees (I e a : M.obj) (x : Real M) := draw M I a (sample I e x)
def cell (I e a F : M.obj) (x : Real M) := read M F (degrees I e a x)

theorem cellD (r : RV A x) (I e a F : M.obj) :
    V A (fun t => cell I e a F (x t)) :=
  (V.const F).rd (d_draw (V.const _) (V.const _) (sampleD r I e))

def RowTail (x y : Real M) := ∀ i : N M, ∃ b : N M, ∀ j, b ≤ j →
  bit x (cp i j) = bit y (cp i j)

theorem unchanged (I e a F : M.obj) {x y : Real M} (h : RowTail x y) :
    cell I e a F x = cell I e a F y := by
  apply congrArg (read M F)
  apply draw_congr
  intro i hi
  rw [sample_at hi,sample_at hi]
  obtain ⟨b,hb⟩ := h (serial M e i)
  exact tail_degree ⟨b,fun j hj => by rw [stripe_bit,stripe_bit,hb j hj]⟩

end IU221FO
