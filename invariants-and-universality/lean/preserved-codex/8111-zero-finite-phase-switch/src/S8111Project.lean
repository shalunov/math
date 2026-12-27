import S8111Commit

/-! Read the actual arena strategy at the current lifted word. Its unique post-finish label forces the raw move into the carried answer. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Phase
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def raw (M : Model.{u}) (s y : M.obj) := firstObj M (read M s y)

theorem selected_step (v : Strategy (arena c k) True s) (r : Run T P k n y)
    (l : finish k ≤ n) (turn : Turn True n) (ans : carried T y (finish k) = R) :
    let x := raw M s y
    let g := snoc (plain y n) n x
    M.mem x T.alphabet ∧ M.mem g T.nodes ∧ M.mem g R ∧
    read M s y = M.ordered x (residual T R g) ∧
    Run T P k (S n) (snoc y n (read M s y)) ∧
    read M (projectionGraph T P k) (snoc y n (read M s y)) = g := by
  have len : depth (arena c k) y = n := r.1.length
  have u : M.mem y (turns (arena c k) True M.omega) := by
    rw [turns_iff,len]
    exact ⟨r.node,turn,n.ok⟩
  obtain ⟨x,L,h,q,b⟩ := (letter T _).mp (v.1.2 _ u)
  have a := v.2 _ u
  rw [len,b] at a
  have j := arena_snoc c k r.node x L
  dsimp only at j
  rw [len] at j
  have t := j.mp a
  have inc := (r.append_iff x L).mpr t
  have rule := t.2
  have p := (r.state l).1.sub
  rw [ans] at p
  have e : n ≠ ask k := (ne_of_lt (tll (trans (earlier k) (later k)) l)).symm
  have d : n ≠ reply k := (ne_of_lt (tll (later k) l)).symm
  rw [rule_plain e d,r.after (refl _) l,ans] at rule
  have m := res_sub T R _ _ rule.1
  have node := p _ m
  have z := child (r.projected (refl _)) h
  rw [r.length (refl _)] at z
  have lab := rule.2.trans (res_nested p node z)
  dsimp only [raw]
  rw [b,fst_pair]
  exact ⟨h,node,m,by rw [lab],inc,by rw [project_read inc,plain_snoc r.1 h q]⟩

theorem projected (v : Strategy (arena c k) True s) (r : Run T P k (depth T h) y)
    (o : read M (projectionGraph T P k) y = h) (l : finish k ≤ depth T h)
    (turn : Turn True (depth T h)) (ans : carried T y (finish k) = R) :
    let x := raw M s y
    let g := snoc h (depth T h) x
    OptionAt T h x ∧ M.mem g R ∧ read M s y = M.ordered x (residual T R g) ∧
    Run T P k (S (depth T h)) (snoc y (depth T h) (read M s y)) ∧
    read M (projectionGraph T P k) (snoc y (depth T h) (read M s y)) = g := by
  have j := selected_step v r l turn ans
  dsimp only at j
  rw [project_read r] at o
  rw [o] at j
  exact ⟨⟨j.1,j.2.1⟩,j.2.2⟩

end IU8111DC.TreeGame.Challenge.Phase
