import IU4102
import IU823NoI
import IU633Omega

/-! Exact play-code crosswalk for the two actual internal AD languages.
This module does not assert a transfer of winning strategies or AD. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU4101ADRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

/-- Reuse the membership of the very same model. -/
@[instance_reducible] def membership (M : Model.{u}) : Membership M.obj M.obj := ⟨fun b a => M.mem a b⟩

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

private theorem two_iff (a x y : M.obj) : IU4102.two a x y ↔ a = M.pair x y := by
  change (∀ z, M.mem z a ↔ z = x ∨ z = y) ↔ _
  exact ⟨fun h => M.ext _ _ fun z => (h z).trans (M.pair_spec x y z).symm,
    by rintro rfl; exact M.pair_spec _ _⟩

theorem pair_iff (p x y : M.obj) : IU4102.pair p x y ↔ p = M.ordered x y := by
  unfold IU4102.pair
  simp only [two_iff]
  exact ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem val_iff (f a b : M.obj) : IU4102.val f a b ↔ M.atPair f a b := by
  unfold IU4102.val Sets.atPair
  simp only [pair_iff]
  change (∃ p, M.mem p f ∧ p = M.ordered a b) ↔ _
  exact ⟨by rintro ⟨_,hp,rfl⟩; exact hp,fun hf => ⟨_,hf,rfl⟩⟩

/-- The actual 4102 graph object, with codomain the model's naturals. -/
def NumericGraph (M : Model.{u}) (X f : M.obj) :=
  IU4102.graph f (IU4102.el X) (IU4102.el M.omega)

private theorem edgeTyped {X f x y : M.obj} (h : NumericGraph M X f)
    (e : M.atPair f x y) : M.mem x X ∧ M.mem y M.omega := by
  obtain ⟨a,b,ha,hb,p⟩ := h.1 _ e
  obtain ⟨rfl,rfl⟩ := op_inj ((pair_iff _ _ _).mp p).symm
  exact ⟨ha,hb⟩

theorem numeric_read {X f x : M.obj} (h : NumericGraph M X f) (hx : M.mem x X) :
    M.mem (read M f x) M.omega ∧
    ∀ y, M.atPair f x y ↔ y = read M f x := by
  obtain ⟨y,e⟩ := h.2 x hx
  have hd : M.atPair f x y := (val_iff _ _ _).mp ((e _).mpr rfl)
  have v : read M f x = y := pick_spec hd (fun z p => (e z).mp ((val_iff _ _ _).mpr p))
  rw [v]
  exact ⟨(edgeTyped h hd).2,fun z => (val_iff _ _ _).symm.trans (e z)⟩

/-- Conversion to the actual public graph-of-function representation,
with no transitivity, external naturals, or set coding assumption. -/
theorem numeric_play_iff (f : M.obj) :
    NumericGraph M M.omega f ↔ Graph (val M f) f := by
  constructor
  · intro h p
    constructor
    · intro hp
      obtain ⟨a,b,ha,_,t⟩ := h.1 _ hp
      have e := (pair_iff _ _ _).mp t
      let i : N M := ⟨a,ha⟩
      have r := numeric_read h ha
      have p' : M.atPair f a b := show M.mem (M.ordered a b) f from e ▸ hp
      have k := (r.2 b).mp p'
      have vi : (val M f i).v = b := by
        change (asN M (read M f a)).v = b
        let j : N M := ⟨read M f a,r.1⟩
        have hh := asN_v j
        exact (congrArg N.v hh).trans k.symm
      exact ⟨i,by rw [vi]; exact e⟩
    · rintro ⟨i,rfl⟩
      have r := numeric_read h i.ok
      let j : N M := ⟨read M f i.v,r.1⟩
      have hh := congrArg N.v (asN_v j)
      exact (r.2 _).mpr hh
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨i,rfl⟩ := (h p).mp hp
      exact ⟨i.v,(val M f i).v,i.ok,(val M f i).ok,(pair_iff _ _ _).mpr rfl⟩
    · intro x hx
      let i : N M := ⟨x,hx⟩
      refine ⟨(val M f i).v,fun z => (val_iff _ _ _).trans ⟨?_,?_⟩⟩
      · intro hd
        obtain ⟨j,e⟩ := (h _).mp hd
        obtain ⟨a,b⟩ := op_inj e
        exact b.trans (congrArg (fun k : N M => (val M f k).v) (N.ext a.symm))
      · rintro rfl; exact (h _).mpr ⟨i,rfl⟩

private theorem div_def {i : Γ → N M} (di : Num A i) :
    Num A (fun a => div2 (i a)) := by
  unfold div2
  apply Num.iter (s:=fun _ => toggle) (Num.const _) di
  let v := Num.norm (V.last A.up)
  unfold toggle
  exact Num.cond (Num.eq v.hi (Num.const _)) (v.lo.cp (Num.const _))
    (v.lo.s.cp (Num.const _))

/-- The actual interleaving of two numerical play streams. Unlike a
binary join it preserves the full numerical move in each position. -/
def interleave (p q : Fn M) (i : N M) :=
  let a := div2 i
  if hi a = 0 then p (lo a) else q (lo a)

def evenMoves (r : Fn M) (i : N M) := r (ev i)
def oddMoves (r : Fn M) (i : N M) := r (S (ev i))

theorem interleave_even (p q : Fn M) (i : N M) : evenMoves (interleave p q) i = p i := by
  simp [evenMoves,interleave,div_even]
theorem interleave_odd (p q : Fn M) (i : N M) : oddMoves (interleave p q) i = q i := by
  have ne : (1 : N M) ≠ 0 := sn (0 : N M)
  simp [oddMoves,interleave,div_odd,ne]

theorem interleave_inverse (r : Fn M) : interleave (evenMoves r) (oddMoves r) = r := by
  funext i
  obtain ⟨j,rfl|rfl⟩ := parity i
  · exact interleave_even _ _ _
  · exact interleave_odd _ _ _

theorem even_inside {r : Fn M} (h : Inside r) : Inside (evenMoves r) := by
  let i := Num.norm (V.root M)
  exact graph_exists ((FnV.fixed h).call (i.add i))
theorem odd_inside {r : Fn M} (h : Inside r) : Inside (oddMoves r) := by
  let i := Num.norm (V.root M)
  exact graph_exists ((FnV.fixed h).call (i.add i).s)
theorem interleave_inside {p q : Fn M} (hp : Inside p) (hq : Inside q) : Inside (interleave p q) := by
  apply graph_exists
  unfold interleave
  let a := div_def (Num.norm (V.root M))
  exact Num.cond (Num.eq a.hi (Num.const 0)) ((FnV.fixed hp).call a.lo) ((FnV.fixed hq).call a.lo)

/-- Keep the actual pair of function graphs on one side and the actual
4102 interleaved graph on the other. -/
theorem split_play (f : M.obj) (hf : NumericGraph M M.omega f) :
    ∃ z, pairPlay (evenMoves (val M f)) (oddMoves (val M f)) z ∧
      graphOf (interleave (evenMoves (val M f)) (oddMoves (val M f))) = f := by
  have g := (numeric_play_iff f).mp hf
  have h : Inside (val M f) := ⟨_,g⟩
  have p := even_inside h
  have q := odd_inside h
  exact ⟨_,⟨_,_,p.graph,q.graph,rfl⟩,by rw [interleave_inverse]; exact h.graph.eq g⟩

theorem merge_play {p q : Fn M} {z : M.obj} (h : pairPlay p q z) :
    NumericGraph M M.omega (graphOf (interleave p q)) ∧
      evenMoves (val M (graphOf (interleave p q))) = p ∧
      oddMoves (val M (graphOf (interleave p q))) = q := by
  obtain ⟨f,g,hp,hq,_⟩ := h
  have h := (interleave_inside ⟨f,hp⟩ ⟨g,hq⟩).graph
  refine ⟨(numeric_play_iff _).mpr (h.fun_eq.symm ▸ h),?_,?_⟩
  · rw [h.fun_eq]; exact funext (interleave_even p q)
  · rw [h.fun_eq]; exact funext (interleave_odd p q)

private def HistorySpec (M : Model.{u}) (n t : N M) (G : M.obj) :=
  ∀ b, M.mem b G ↔ ∃ i : N M, i < n ∧ b = M.ordered i.v (look t i).v

/-- Form the actual finite-function graph from a numerical word. -/
def decodeHistory (M : Model.{u}) (n t : N M) := pick M.empty (HistorySpec M n t)

/-- Canonical finite word for a literal internal history. -/
def encodeHistory (M : Model.{u}) (n : N M) (G : M.obj) := tab n (val M G)

theorem decodeHistory_spec (M : Model.{u}) (n t : N M) :
    HistorySpec M n t (decodeHistory M n t) := by
  let i := Num.norm (V.root M)
  have d : V (base M) (fun x => M.ordered x (look t (asN M x)).v) :=
    (V.root M).ord ((Num.const t).look i).v
  obtain ⟨G,h⟩ := replace n.v d
  have e : HistorySpec M n t G := by
    intro p
    rw [h]
    constructor
    · rintro ⟨x,hx,rfl⟩
      let i : N M := ⟨x,IU633FO.below hx⟩
      exact ⟨i,hx,by
        change M.ordered i.v (look t (asN M i.v)).v = M.ordered i.v (look t i).v
        rw [asN_v]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.v,hi,by rw [asN_v]⟩
  have eq : decodeHistory M n t = G :=
    pick_spec e (fun y hy => M.ext _ _ fun p => (hy p).trans (e p).symm)
  rwa [eq]

theorem decoded_finite_graph (M : Model.{u}) (n t : N M) :
    NumericGraph M n.v (decodeHistory M n t) := by
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := (decodeHistory_spec M n t p).mp hp
    exact ⟨i.v,(look t i).v,hi,(look t i).ok,(pair_iff _ _ _).mpr rfl⟩
  · intro x hx
    let i : N M := ⟨x,IU633FO.below hx⟩
    refine ⟨(look t i).v,fun z => (val_iff _ _ _).trans ⟨?_,?_⟩⟩
    · intro h
      obtain ⟨j,_,p⟩ := (decodeHistory_spec M n t _).mp h
      obtain ⟨e,w⟩ := op_inj p
      exact w.trans (congrArg (fun k : N M => (look t k).v) (N.ext e.symm))
    · rintro rfl
      exact (decodeHistory_spec M n t _).mpr ⟨i,hx,rfl⟩

/-- Decode the canonical numerical word to the *same* original finite
history graph, without choosing a representative. -/
theorem history_round_trip {n : N M} {G : M.obj} (hG : NumericGraph M n.v G) :
    decodeHistory M n (encodeHistory M n G) = G := by
  apply M.ext
  intro b
  rw [decodeHistory_spec]
  have reads (i : N M) (hi : i < n) :
      (look (encodeHistory M n G) i).v = read M G i.v := by
    rw [encodeHistory,look_tab (fnVal M G) hi]
    have hh := (numeric_read hG hi).1
    let j : N M := ⟨read M G i.v,hh⟩
    exact congrArg N.v (asN_v j)
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [reads i hi]
    exact (numeric_read hG hi).2 _ |>.mpr rfl
  · intro hx
    obtain ⟨x,y,ha,_,m⟩ := hG.1 b hx
    let i : N M := ⟨x,IU633FO.below ha⟩
    have e := (pair_iff _ _ _).mp m
    have j : M.atPair G x y := show M.mem (M.ordered x y) G from e ▸ hx
    refine ⟨i,ha,?_⟩
    rw [reads i ha,← (numeric_read hG ha).2 y |>.mp j]
    exact e

/-- Every canonical re-encoding preserves exactly all entries of the
decoded internal finite word. -/
theorem history_code_readback (M : Model.{u}) (n t i : N M) (hi : i < n) :
    look (encodeHistory M n (decodeHistory M n t)) i = look t i := by
  rw [encodeHistory,look_tab (fnVal M _) hi]
  let j := look t i
  have x : M.atPair (decodeHistory M n t) i.v j.v :=
    (decodeHistory_spec M n t _).mpr ⟨i,hi,rfl⟩
  have e := (numeric_read (decoded_finite_graph M n t) hi).2 _ |>.mp x
  change asN M (read M (decodeHistory M n t) i.v) = j
  rw [←e,asN_v]

def Charged (i : N M) : Prop := hi (div2 i) = 0

private theorem charged_zero (M : Model.{u}) : Charged (0 : N M) := by
  unfold Charged
  calc
    hi (div2 (0 : N M)) = hi (div2 (ev (0 : N M))) := congrArg (fun k => hi (div2 k)) ev0.symm
    _ = 0 := by rw [div_even,hi_cp]

private theorem charged_succ (i : N M) : Charged (S i) ↔ ¬ Charged i := by
  unfold Charged
  rw [div_step]
  by_cases h : hi (div2 i) = 0
  · have one : (1 : N M) ≠ 0 := sn (0 : N M)
    simp [toggle,h,one]
  · simp [toggle,h]

/-- Every actual turn set accepted by IU4102 is exactly even parity,
also on nonstandard model naturals. -/
theorem literal_turn_parity {T : M.obj} (turns : IU4102.turns M.omega T) (i : N M) :
    M.mem i.v T ↔ Charged i := by
  apply D.ind (r:=fun i => M.mem i.v T ↔ Charged i) _ _ _ i
  · let i := Num.norm (V.root M)
    exact (i.v.mem (V.const T)).iff (Num.eq (div_def i).hi (Num.const 0))
  · exact ⟨fun _ => charged_zero M,fun _ =>
      (turns.2 _ (0 : N M).ok).1 (M.empty_spec)⟩
  · intro i h
    have e : IU4102.succ i.v (S i).v := fun _ => IU633FO.succMem
    exact ((turns.2 _ i.ok).2 _ e).trans ((not_congr h).trans (charged_succ i).symm)

/-- There actually is an internal turn set with that parity, and it
satisfies the literal old turn predicate. -/
theorem actual_turns (M : Model.{u}) :
    ∃ T : M.obj, IU4102.turns M.omega T ∧ ∀ i : N M, M.mem i.v T ↔ Charged i := by
  obtain ⟨T,h⟩ := sep M.omega (M:=M) (p:=fun x => Charged (asN M x))
    (Num.eq (div_def (Num.norm (V.root M))).hi (Num.const 0))
  have eq (i : N M) : M.mem i.v T ↔ Charged i := by
    rw [h,asN_v,and_iff_right i.ok]
  refine ⟨T,⟨fun x hx => ((h x).mp hx).1,fun x hx => ⟨?_,?_⟩⟩,eq⟩
  · intro empty
    have e : x = M.empty := M.ext _ _ fun z => ⟨fun h => (empty z h).elim,
      fun h => (M.empty_spec _ h).elim⟩
    subst x
    exact (eq 0).mpr (charged_zero M)
  · intro y e
    let i : N M := ⟨x,hx⟩
    have ey : y = (S i).v := M.ext _ _ fun z =>
      (e z).trans (IU633FO.succMem (M:=M) (i:=i) (x:=z)).symm
    rw [ey]
    change M.mem (S i).v T ↔ ¬ M.mem i.v T
    exact (eq (S i)).trans ((charged_succ i).trans (not_congr (eq i).symm))
 

/-- Drop a literal number of full rounds from the public paired history. -/
def backLeft (w k : N M) := iter w (fun _ x => lo x) k

private theorem leftStep (M : Model.{u}) :
    Step (M:=M) (fun _ x => lo x) := by
  exact fun _ h => Num.lo h

private theorem leftDef {w k : Γ → N M} (dw : Num A w) (dk : Num A k) :
    Num A (fun a => backLeft (w a) (k a)) :=
  Num.iter dw dk (Num.norm (V.last A.up)).lo

private theorem backLeft_shift (w k : N M) :
    backLeft w (S k) = backLeft (lo w) k := by
  let f := Num.norm (V.root M)
  apply D.ind (r:=fun k => backLeft w (S k) = backLeft (lo w) k) _ _ _ k
  · exact Num.eq (leftDef (Num.const w) f.s) (leftDef (Num.const w).lo f)
  · unfold backLeft
    rw [iter_succ _ (leftStep M), iter_zero _ (leftStep M), iter_zero _ (leftStep M)]
  · intro i h
    unfold backLeft at h ⊢
    rw [iter_succ w (leftStep M), iter_succ (lo w) (leftStep M)]
    exact congrArg lo h

/-- Actual arithmetic decoding of each prior round of the public game
history. This uses internal induction, including nonstandard histories. -/
theorem paired_history_read {p q : Fn M} (hp : Inside p) (hq : Inside q)
    {i n : N M} (hin : i < n) :
    hi (backLeft (history p q n) (cut (pred n) i)) = cp (p i) (q i) := by
  apply D.ind (r:=fun n => i < n →
    hi (backLeft (history p q n) (cut (pred n) i)) = cp (p i) (q i)) _ _ _ n hin
  · let t := Num.norm (V.root M)
    exact D.imp (Num.lt (Num.const i) t) (Num.eq
      (leftDef (Num.history (FnV.fixed hp) (FnV.fixed hq) t) (t.pred.cut (Num.const i))).hi
      (Num.const (cp (p i) (q i))))
  · exact fun e => (lt0 i e).elim
  · intro k ih e
    rw [hist_s hp hq,pred_s]
    rcases ltS.mp e with h|h
    · subst k
      rw [(cut_le i i).mpr (IU823FO.refl i)]
      unfold backLeft
      rw [iter_zero _ (leftStep M),hi_cp]
    · rw [cutstep h,backLeft_shift,lo_cp]
      exact ih h


/-- Equality of literal paired history numbers is precisely agreement of
both completed streams up to that same internal round. -/
theorem paired_history_eq_iff {p q p' q' : Fn M}
    (hp : Inside p) (hq : Inside q) (hp' : Inside p') (hq' : Inside q') (n : N M) :
    history p q n = history p' q' n ↔
      ∀ i : N M, i < n → p i = p' i ∧ q i = q' i := by
  constructor
  · intro e i hi
    have a := paired_history_read hp hq hi
    have b := paired_history_read hp' hq' hi
    rw [e] at a
    have c := a.symm.trans b
    exact ⟨by simpa using congrArg lo c,by simpa using congrArg IU823FO.hi c⟩
  · apply D.ind (r:=fun n => (∀ i : N M, i < n → p i = p' i ∧ q i = q' i) →
      history p q n = history p' q' n) _ _ _ n
    · let ni := Num.norm (V.up (V.root M))
      let i := Num.norm (V.last (base M))
      let n := Num.norm (V.root M)
      exact D.imp (D.allN (D.imp (Num.lt i ni) (D.and
        (Num.eq ((FnV.fixed hp).call i) ((FnV.fixed hp').call i))
        (Num.eq ((FnV.fixed hq).call i) ((FnV.fixed hq').call i)))))
        (Num.eq (Num.history (FnV.fixed hp) (FnV.fixed hq) n)
          (Num.history (FnV.fixed hp') (FnV.fixed hq') n))
    · intro _
      rw [hist_zero hp hq,hist_zero hp' hq']
    · intro k ih e
      have ek := e k (next k)
      rw [hist_s hp hq,hist_s hp' hq',ek.1,ek.2,
        ih (fun i hi => e i (IU823FO.trans hi (next k)))]

private theorem ev_le {a b : N M} (e : a ≤ b) : ev a ≤ ev b := by
  rcases e with rfl|h
  · exact IU823FO.refl _
  · exact le_of_lt (IU823FO.trans (next _) (evlt h))

private theorem ev_lt_iff {a b : N M} : ev a < ev b ↔ a < b :=
  ⟨fun h => (split_lt a b).elim id fun u => (nlt (ev_le u) h).elim,
    fun h => IU823FO.trans (next _) (evlt h)⟩

private theorem ev_le_iff {a b : N M} : ev a ≤ ev b ↔ a ≤ b :=
  ⟨fun h => (total a b).elim id fun u => (nlt h (ev_lt_iff.mpr u)).elim,ev_le⟩

private theorem odd_lt_even_iff {a b : N M} : S (ev a) < ev b ↔ a < b :=
  ⟨fun h => ev_lt_iff.mp (IU823FO.trans (next _) h),evlt⟩

/-- The actual original restricted graph, not a Lean list or external
finite history. The length is an internal natural. -/
def literalPrefix (r : Fn M) (n : N M) :=
  decodeHistory M n (tab n r)

theorem literalPrefix_spec {r : Fn M} (hr : Inside r) (n : N M) (z : M.obj) :
    M.mem z (literalPrefix r n) ↔ ∃ i : N M, i < n ∧ z = M.ordered i.v (r i).v := by
  unfold literalPrefix
  rw [decodeHistory_spec]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,by simpa [look_tab hr hi] using e⟩
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,by simpa [look_tab hr hi] using e⟩

theorem literalPrefix_eq_iff {r r' : Fn M} (hr : Inside r) (hr' : Inside r') (n : N M) :
    literalPrefix r n = literalPrefix r' n ↔ ∀ i : N M, i < n → r i = r' i := by
  constructor
  · intro eq i hi
    have e := (literalPrefix_spec hr n _).mpr ⟨i,hi,rfl⟩
    rw [eq] at e
    obtain ⟨j,_,a⟩ := (literalPrefix_spec hr' n _).mp e
    obtain ⟨b,c⟩ := op_inj a
    exact N.ext (c.trans (congrArg (fun x : N M => (r' x).v) (N.ext b.symm)))
  · intro eq
    apply M.ext
    intro z
    rw [literalPrefix_spec hr,literalPrefix_spec hr']
    exact ⟨by rintro ⟨i,hi,e⟩; exact ⟨i,hi,by simpa only [eq i hi] using e⟩,
      by rintro ⟨i,hi,e⟩; exact ⟨i,hi,by simpa only [eq i hi]⟩⟩

/-- First-player decision keys classify the exact original histories of
length twice the round. Both games use the *same* internal naturals. -/
theorem first_keys_eq_iff {p q p' q' : Fn M}
    (hp : Inside p) (hq : Inside q) (hp' : Inside p') (hq' : Inside q') (n : N M) :
    cp n (history p q n) = cp n (history p' q' n) ↔
      literalPrefix (interleave p q) (ev n) = literalPrefix (interleave p' q') (ev n) := by
  have g (p q : Fn M) (n : N M) : hi (cp n (history p q n)) = history p q n := hi_cp _ _
  have b : cp n (history p q n) = cp n (history p' q' n) ↔ history p q n = history p' q' n :=
    ⟨fun h => (g p q n).symm.trans ((congrArg hi h).trans (g p' q' n)),congrArg (cp n)⟩
  have ne : (1 : N M) ≠ 0 := sn (0 : N M)
  rw [b,paired_history_eq_iff hp hq hp' hq',literalPrefix_eq_iff
    (interleave_inside hp hq) (interleave_inside hp' hq')]
  constructor
  · intro e i hi
    obtain ⟨j,rfl|rfl⟩ := parity i
    · simpa [interleave,div_even] using (e j (ev_lt_iff.mp hi)).1
    · simpa [interleave,div_odd,ne] using (e j (odd_lt_even_iff.mp hi)).2
  · intro e j h
    exact ⟨by simpa [interleave,div_even] using e (ev j) (ev_lt_iff.mpr h),
      by simpa [interleave,div_odd,ne] using e (S (ev j)) (evlt h)⟩

/-- Second-player keys also record the *current* first move. Their
literal original history is exactly one internal move longer. -/
theorem second_keys_eq_iff {p q p' q' : Fn M}
    (hp : Inside p) (hq : Inside q) (hp' : Inside p') (hq' : Inside q') (n : N M) :
    cp (cp n (history p q n)) (p n) = cp (cp n (history p' q' n)) (p' n) ↔
      literalPrefix (interleave p q) (S (ev n)) = literalPrefix (interleave p' q') (S (ev n)) := by
  have b : cp (cp n (history p q n)) (p n) = cp (cp n (history p' q' n)) (p' n) ↔
      history p q n = history p' q' n ∧ p n = p' n :=
    ⟨fun h => ⟨by simpa only [lo_cp,hi_cp] using congrArg (fun k => hi (lo k)) h,
      by simpa only [hi_cp] using congrArg hi h⟩,
      by rintro ⟨h,k⟩; rw [h,k]⟩
  have ne : (1 : N M) ≠ 0 := sn (0 : N M)
  rw [b,paired_history_eq_iff hp hq hp' hq',literalPrefix_eq_iff
    (interleave_inside hp hq) (interleave_inside hp' hq')]
  constructor
  · rintro ⟨e,current⟩ i hi
    obtain ⟨j,rfl|rfl⟩ := parity i
    · have jle := ev_le_iff.mp (ltS.mp hi)
      rcases jle with rfl|h
      · simpa [interleave,div_even] using current
      · simpa [interleave,div_even] using (e j h).1
    · simpa [interleave,div_odd,ne] using (e j (ev_lt_iff.mp (ss.mp hi))).2
  · intro e
    refine ⟨fun j h => ⟨?_,?_⟩,?_⟩
    · simpa [interleave,div_even] using e (ev j) (ltS.mpr (ev_le (le_of_lt h)))
    · simpa [interleave,div_odd,ne] using e (S (ev j)) (ss.mpr (ev_lt_iff.mpr h))
    · simpa [interleave,div_even] using e (ev n) (next _)

end IU4101ADRecoding
