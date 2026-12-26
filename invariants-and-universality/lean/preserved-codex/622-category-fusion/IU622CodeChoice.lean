import IU622Omission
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

def PlayPred (M : Model.{u}) (P : Fn M → Fn M → Prop) (z : M.obj) :=
  ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧ P (val M f) (val M g)

def Plays (P : Fn M → Fn M → Prop) (first : Prop) :=
  ∃ s : M.obj, ∀ p q : Fn M, Inside p → Inside q →
    (∀ n, if first then p n = val M s (cp n (history p q n))
       else q n = val M s (cp (cp n (history p q n)) (p n))) →
      (P p q ↔ first)

/-- The game is literally an internal set of pairs of internal play graphs. -/
theorem determined (ad : AD M) {P : Fn M → Fn M → Prop}
    (d : D (base M) (PlayPred M P)) : Plays P True ∨ Plays P False := by
  let B := M.power (M.power (M.power M.omega))
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) d
  have ok : ∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z := by
    intro z hz
    obtain ⟨f,g,eq,u,v,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,u,v,eq⟩
  have payoff : ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ P p q) := by
    intro p q hp hq
    constructor
    · rintro ⟨_,⟨u,v,b,c,rfl⟩,hz⟩
      obtain ⟨f,g,eq,hf,hg,a⟩ := ((e _).mp hz).2
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
      rwa [b.fun_eq,c.fun_eq] at a
    · intro b
      obtain ⟨f,hf⟩ := hp
      obtain ⟨g,hg⟩ := hq
      refine ⟨_,⟨_,_,hf,hg,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [hf.fun_eq],
        by rwa [hg.fun_eq],by rwa [hf.fun_eq,hg.fun_eq]⟩⟩
      have fB : M.mem f B := graph_bound hf
      have gB : M.mem g B := graph_bound hg
      apply (M.power_spec _ _).mpr
      intro x hx
      rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
        apply (M.power_spec _ _).mpr <;> intro y hy <;>
        rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption
  have useWin : ∀ player, Wins M W player → Plays P player := by
    rintro player ⟨s,⟨S',hs⟩,win⟩
    refine ⟨S',?_⟩
    intro p q hp hq play
    rw [hs.fun_eq] at play
    exact (payoff _ _ hp hq).symm.trans (win p q hp hq play)
  exact (ad W ok).imp (useWin _) (useWin _)

def ask (M : Model.{u}) (s t : M.obj) (n h : N M) :=
  cp h (cp (val M s (cp n h)) (val M t n))
def question (M : Model.{u}) (s t : M.obj) (n : N M) :=
  val M s (cp n (iter 0 (ask M s t) n))

def replyStep (M : Model.{u}) (s : M.obj) (i n h : N M) :=
  cp h (cp i (val M s (cp (cp n h) i)))
def reply (M : Model.{u}) (s : M.obj) (i n : N M) :=
  val M s (cp (cp n (iter 0 (replyStep M s i) n)) i)
def chooser (M : Model.{u}) (s : M.obj) (i : N M) := tape (reply M s i)

theorem rvChooser (v : V A f) (a : Num A i) :
    RV A (fun b => chooser M (f b) (i b)) := by
  apply FnV.tape
  unfold FnV reply replyStep
  fx

def RealPred (M : Model.{u}) (P : N M → Real M → Prop) : Prop :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M},
    Num A i → RV A x → D A (fun v => P (i v) (x v))

/-- Choice of countably many real codes from AD alone. The witness is a
single internal strategy graph, with a definable evaluation at every index. -/
theorem code_choice (ad : AD M) {P : N M → Real M → Prop} (d : RealPred M P)
    (exists_code : ∀ n, ∃ x, P n x) : ∃ s, ∀ i, P i (chooser M s i) := by
  let goal := fun p q : Fn M => ¬P (p 0) (tape q)
  have dg : D (base M) (PlayPred M goal) := by
    unfold PlayPred goal
    apply D.ex
    apply D.ex
    apply D.and
    · fo
    apply D.and
    · fg
    apply D.and
    · fg
    apply D.neg
    apply d
    · fd
    · apply FnV.tape; fg
  rcases determined ad dg with ⟨s,w⟩|⟨s,w⟩
  · obtain ⟨x,hx⟩ := exists_code (val M s (cp 0 0))
    let t := cantor x
    let p := question M s t
    have hp : Inside p := graph_exists (by unfold p question ask; fx)
    have hq := fnVal M t
    have hs : Step (ask M s t) := by intro Γ A i j b c; unfold ask; fd
    have hh : Inside (iter 0 (ask M s t)) := graph_exists (by unfold ask; fx)
    have hist := hist_calc hp hq hh (iter_zero _ hs) (iter_succ _ hs)
    have lose := (w p _ hp hq (fun n => by rw [hist,ite_eq_left trivial]; rfl)).mpr trivial
    apply False.elim
    apply lose
    change P (val M s (cp 0 (iter 0 (ask M s t) 0))) (realOf M (cantor x))
    rw [iter_zero _ hs,real_cantor]
    exact hx
  · refine ⟨s,?_⟩
    intro i
    have hp : Inside (M:=M) (fun _ => i) := graph_exists (Num.const _)
    have hq : Inside (reply M s i) := graph_exists (by unfold reply replyStep; fx)
    have hs : Step (replyStep M s i) := by intro Γ A j k b c; unfold replyStep; fd
    have hh : Inside (iter 0 (replyStep M s i)) := graph_exists (by unfold replyStep; fx)
    have hist := hist_calc hp hq hh (iter_zero _ hs) (iter_succ _ hs)
    apply Classical.byContradiction
    exact (w _ _ hp hq (fun n => by rw [hist,ite_eq_right (fun h => h)]; rfl)).mp

end IU622F
