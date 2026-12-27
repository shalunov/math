import I8111Local

/-! Uniform expressions for the existing reachability predicates while the announced set Q varies. On a pruned Q they reduce to the original definitions. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


open Reachability
def targets (T : Tree M) (P Q : M.obj) :=
  Chart.part M Q (fun y => M.mem y (missing T P))

def option (T : Tree M) (Q h x : M.obj) :=
  M.mem x T.alphabet ∧ M.mem (snoc h (depth T h) x) Q

def forceRow (T : Tree M) (Q F a h : M.obj) :=
  (Turn True (depth T h) ∧ ∃ x, option T Q h x ∧ Cell M F a (Reachability.child T h x)) ∨
  (¬Turn True (depth T h) ∧ ∀ x, option T Q h x → Cell M F a (Reachability.child T h x))

def supports (T : Tree M) (P Q F : M.obj) :=
  ∀ a h, Cell M F a h → M.mem h Q ∧
    (M.mem h (targets T P Q) ∨ ∃ b, M.mem b a ∧ forceRow T Q F b h)

def stage (T : Tree M) (P Q a h : M.obj) :=
  ∃ F, supports T P Q F ∧ Cell M F a h

def won (T : Tree M) (P Q h : M.obj) := ∃ a, M.Ordinal a ∧ stage T P Q a h

def region (T : Tree M) (P Q : M.obj) := Chart.part M Q (won T P Q)

def height (T : Tree M) (P Q h : M.obj) :=
  pick M.empty (fun a => M.Ordinal a ∧ stage T P Q a h ∧ ∀ b, M.mem b a → ¬stage T P Q b h)

def rankGraph (T : Tree M) (P Q : M.obj) := draw M Q (height T P Q)

theorem targetsD (T : Tree M) (P : M.obj) (a : V C u) :
    V C (fun i => targets T P (u i)) :=
  partD (P:=fun _ h => M.mem h (missing T P)) a ((V.last C).mem (V.const _))

theorem optD (T : Tree M) (a : V C u) (b : V C v) (x : V C d) :
    D C (fun i => option T (u i) (v i) (d i)) :=
  (x.mem (V.const _)).and ((snocD b (depthD T b) x).mem a)

theorem rowD (T : Tree M) (a : V C u) (b : V C v) (w : V C d) (z : V C e) :
    D C (fun i => forceRow T (u i) (v i) (d i) (e i)) := by
  let l := turnD True (depthD T z)
  let x := V.last C
  let q := optD T a.up z.up x
  let r := cellD b.up w.up (Reachability.childD T z.up x)
  apply D.or
  · apply D.and l; apply D.ex; exact q.and r
  apply D.and l.neg; apply D.all; exact q.imp r

theorem supportD (T : Tree M) (P : M.obj) (a : V C u) (b : V C v) :
    D C (fun i => supports T P (u i) (v i)) := by
  apply D.all; apply D.all
  let x := V.last C.up
  let y := (V.last C).up
  apply D.imp (cellD b.up.up y x)
  apply D.and (x.mem a.up.up)
  apply D.or (x.mem (targetsD T P a.up.up))
  apply D.ex
  let w := V.last C.up.up
  exact (w.mem y.up).and (rowD T a.up.up.up b.up.up.up w x.up)

theorem stageD (T : Tree M) (P : M.obj) (a : V C u) (b : V C v) (w : V C d) :
    D C (fun i => stage T P (u i) (v i) (d i)) := by
  apply D.ex
  exact (supportD T P a.up (V.last C)).and (cellD (V.last C) b.up w.up)

theorem wonD (T : Tree M) (P : M.obj) (a : V C u) (w : V C v) :
    D C (fun i => won T P (u i) (v i)) := by
  apply D.ex
  exact (Reach.ordinalD (V.last C)).and (stageD T P a.up (V.last C) w.up)

theorem regionD (T : Tree M) (P : M.obj) (a : V C u) :
    V C (fun i => region T P (u i)) :=
  partD (P:=fun i => won T P (u i)) a (wonD T P a.up (V.last C))

theorem heightD (T : Tree M) (P : M.obj) (a : V C u) (w : V C v) :
    V C (fun i => height T P (u i) (v i)) := by
  apply V.pick (r:=fun i y => M.Ordinal y ∧ stage T P (u i) y (v i) ∧
    ∀ b, M.mem b y → ¬stage T P (u i) b (v i)) (V.const _)
  apply D.and (Reach.ordinalD (V.last C))
  apply D.and (stageD T P a.up (V.last C) w.up)
  apply D.all
  exact ((V.last C.up).mem (V.last C).up).imp
    (stageD T P a.up.up (V.last C.up) w.up.up).neg

theorem rankGraphD (T : Tree M) (P : M.obj) (a : V C u) :
    V C (fun i => rankGraph T P (u i)) :=
  drawD (F:=fun i => height T P (u i)) a (heightD T P a.up (V.last C))

theorem region_eq (r : Positive.Region T P Q B F X G) :
    region T P Q = X ∧ rankGraph T P Q = G := by
  constructor
  · apply M.ext
    intro h
    rw [region,Chart.part_spec (wonD T P (V.const Q) (V.root M)),r.stable.region]
    exact ⟨And.right,fun t => ⟨t.node,t⟩⟩
  have y := draw_spec Q (heightD T P (V.const Q) (V.root M))
  have a : Maps M Q B (rankGraph T P Q) := y.maps (fun h x => by
    change M.mem (rank r.tree.tree (goals r.tree.tree (missing T P)) True h) B
    rw [← r.stable.value _ x]
    exact r.stable.graph.2 h x)
  apply a.ext r.stable.graph
  intro h x
  exact (y.get x).trans (r.stable.value h x).symm

end IU8111DC.TreeGame.Challenge.Zero
