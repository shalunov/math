import IU632Full
import IU632Prefix

/-! The Davis game on the model's Cantor space. I offers two proper
extensions with a common stem and opposite last bits. II chooses the last
bit. Every natural move denotes a legal offer or selection. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ.Davis
open Classical
universe u
variable {M : Model.{u}} {p q : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {w a b i : Γ → N M} {f g : Γ → Fn M}
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

/-- I's move a gives an absolute end index and a code for the stem.
A proposed end inside the existing word is moved up to the first free bit. -/
def atBit (w a : N M) := if lo a < lo w then lo w else lo a
def extend (w a b : N M) :=
  tab (S (atBit w a)) (fun j =>
    if j < lo w then look w j else if j < atBit w a then look (hi a) j else b)
def path (p q : Fn M) := iter 0 (fun i w => extend w (p i) (q i))
def result (p q : Fn M) := tape (lim (path p q))

theorem num_atBit (hw : Num A w) (ha : Num A a) :
    Num A (fun t => atBit (w t) (a t)) := by unfold atBit; fd

theorem num_extend (hw : Num A w) (ha : Num A a) (hb : Num A b) :
    Num A (fun t => extend (w t) (a t) (b t)) := by
  apply Num.tab (num_atBit hw ha).s
  unfold FnV
  repeat' first | with_reducible apply num_atBit | fo6

theorem num_path (hf : FnV A f) (hg : FnV A g) (hi : Num A i) :
    Num A (fun t => path (f t) (g t) (i t)) :=
  Num.iter (s:=fun t j u => extend u (f t j) (g t j)) (Num.const _) hi
    (num_extend (Num.norm (V.last _)) (hf.up.up.call (Num.norm (V.last _).up))
      (hg.up.up.call (Num.norm (V.last _).up)))

theorem fn_lim (hf : FnV A f) (hg : FnV A g) :
    FnV A (fun t => lim (path (f t) (g t))) :=
  (num_path hf.up hg.up (Num.norm (V.last A)).s).look (Num.norm (V.last A))

theorem rv_result (hf : FnV A f) (hg : FnV A g) :
    RV A (fun t => result (f t) (g t)) := (fn_lim hf hg).tape

theorem extend_step (hp : Inside p) (hq : Inside q) :
    Step (fun i w => extend w (p i) (q i)) :=
  fun hi hw => num_extend hw ((FnV.fixed hp).call hi) ((FnV.fixed hq).call hi)

theorem path_zero (hp : Inside p) (hq : Inside q) : path p q 0 = 0 :=
  iter_zero _ (extend_step hp hq)
theorem path_s (hp : Inside p) (hq : Inside q) (i : N M) :
    path p q (S i) = extend (path p q i) (p i) (q i) :=
  iter_succ _ (extend_step hp hq) _

theorem end_le (w a : N M) : lo w ≤ atBit w a := by
  unfold atBit
  split
  · exact refl _
  · exact (total _ _).resolve_right (by assumption)

theorem size_extend (w a b : N M) : lo (extend w a b) = S (atBit w a) := lo_tab _ _

theorem read_extend {w a b j : N M} (h : j < lo (extend w a b)) :
    look (extend w a b) j =
      if j < lo w then look w j else if j < atBit w a then look (hi a) j else b := by
  rw [size_extend] at h
  exact look_tab (a:=fun j => if j < lo w then look w j else
    if j < atBit w a then look (hi a) j else b) (graph_exists (by fw)) h

theorem path_chain (hp : Inside p) (hq : Inside q) : Chain (path p q) := by
  have grow (w a b : N M) : lo w < lo (extend w a b) := by
    rw [size_extend]; exact ltS.mpr (end_le _ _)
  refine ⟨graph_exists (num_path (FnV.fixed hp) (FnV.fixed hq) (Num.norm (V.root M))),
    ?_, ?_⟩
  · intro i; rw [path_s hp hq]; exact grow _ _ _
  · intro i; rw [path_s hp hq]
    refine ⟨.inr (grow _ _ _), fun j hj => ?_⟩
    rw [read_extend (trans hj (grow _ _ _)), ite_eq_left hj]

theorem bit_result (hp : Inside p) (hq : Inside q) {i j : N M} (h : j < lo (path p q i)) :
    bit (result p q) j = IU823FO.bool (look (path p q i) j) := by
  have hl := (fn_lim (A:=base M) (FnV.fixed hp) (FnV.fixed hq)).internal M.empty
  exact (hl.bit_tape _).trans (congrArg IU823FO.bool ((path_chain hp hq).readout h))

theorem selection (hp : Inside p) (hq : Inside q) (i : N M) :
    bit (result p q) (atBit (path p q i) (p i)) = IU823FO.bool (q i) := by
  have h : atBit (path p q i) (p i) < lo (path p q (S i)) := by
    rw [path_s hp hq, size_extend]; exact next _
  rw [bit_result hp hq h]
  rw [path_s hp hq] at h ⊢
  rw [read_extend h, ite_eq_right (nlt (end_le _ _)), ite_eq_right (ir _)]

/-- The payoff is a set of pairs of internal play tables, separated by
the membership formula for the resulting branch. -/
theorem payoff (M : Model.{u}) (U : M.obj) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
      ∀ p q : Fn M, Inside p → Inside q →
        ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ M.mem (result p q).v U) := by
  let B := M.power (M.power (M.power M.omega))
  let wins := fun z => ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧
    Graph (val M g) g ∧ M.mem (result (val M f) (val M g)).v U
  have d : D (base M) wins := by
    unfold wins
    repeat' first | with_reducible apply rv_result | fo6
  obtain ⟨W, h⟩ := sep (M.power (M.power B)) d
  refine ⟨W, ?_, fun p q hp hq => ⟨?_, ?_⟩⟩
  · intro z hz
    obtain ⟨f, g, e, hf, hg, _⟩ := ((h z).mp hz).2
    exact ⟨_, _, f, g, hf, hg, e⟩
  · rintro ⟨z, ⟨f, g, hf, hg, rfl⟩, hz⟩
    obtain ⟨u, v, e, _, _, ok⟩ := ((h _).mp hz).2
    obtain ⟨rfl, rfl⟩ := op_inj (M:=M) e
    rwa [hf.fun_eq, hg.fun_eq] at ok
  · intro ok
    let f := graphOf p
    let g := graphOf q
    have fb : M.mem f B := graph_bound hp.graph
    have gb : M.mem g B := graph_bound hq.graph
    refine ⟨M.ordered f g, ⟨_, _, hp.graph, hq.graph, rfl⟩, (h _).mpr ⟨?_, _, _, rfl,
      by rw [hp.graph.fun_eq]; exact hp.graph, by rw [hq.graph.fun_eq]; exact hq.graph, ?_⟩⟩
    · apply (M.power_spec _ _).mpr
      intro x hx
      rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
        apply (M.power_spec _ _).mpr <;> intro y hy <;>
        rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption
    · simpa only [f, g, hp.graph.fun_eq, hq.graph.fun_eq] using ok

end InvariantsUniversality.Chapter6.InternalJ.Davis
