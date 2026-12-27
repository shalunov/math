import I8111Goals

/-! Uniformly compute the original reachability region, least ranks and least admissible move while the target varies. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


def zone (T : Tree M) (H : M.obj) := Chart.part M T.nodes (Won T H False)
def ranks (T : Tree M) (H : M.obj) := draw M T.nodes (rank T H False)
def advance (T : Tree M) (L H h : M.obj) := move T H (zone T H) (ranks T H) L h

theorem varyingStage (T : Tree M) (a : V C u) (b : V C v) (c : V C d) :
    D C (fun i => Stage T (u i) False (v i) (d i)) := by
  apply D.ex
  refine D.and ?_ (cellD (V.last C) b.up c.up)
  apply D.all; apply D.all
  let z := V.last C.up.up
  let e := (V.last C.up).up
  let t := (V.last C).up.up
  apply D.imp (cellD t e z)
  apply D.and (z.mem (V.const _))
  apply D.or (z.mem a.up.up.up)
  apply D.ex
  let w := V.last C.up.up.up
  exact (w.mem e.up).and (forcedD T False t.up w z.up)

theorem zoneD (T : Tree M) (a : V C u) : V C (fun i => zone T (u i)) := by
  apply partD (P:=fun i => Won T (u i) False) (V.const _)
  apply D.ex
  exact (Reach.ordinalD (V.last _)).and (varyingStage T a.up.up (V.last _) (V.last C).up)

theorem ranksD (T : Tree M) (a : V C u) : V C (fun i => ranks T (u i)) := by
  apply drawD (F:=fun i => rank T (u i) False) (V.const _)
  apply V.pick (r:=fun i : Γ × M.obj => Earliest T (u i.1) False i.2) (V.const _)
  apply D.and (Reach.ordinalD (V.last _))
  apply D.and (varyingStage T a.up.up (V.last _) (V.last C).up)
  apply D.all
  exact ((V.last C.up.up).mem (V.last C.up).up).imp
    (varyingStage T a.up.up.up (V.last _) (V.last C).up.up).neg

theorem variableEligible (T : Tree M) (a : V C u) (b : V C v) (c : V C d) :
    D C (fun i => Eligible T (u i) (zone T (u i)) (ranks T (u i)) (v i) (d i)) :=
  let l := Reachability.childD T b c
  let q := zoneD T a
  let t := ranksD T a
  (optionD T b c).and ((b.mem q).imp ((b.mem a).neg.imp
    ((l.mem q).and ((t.rd l).mem (t.rd b)))))

theorem advanceD (T : Tree M) (L : M.obj) (a : V C u) (b : V C v) :
    V C (fun i => advance T L (u i) (v i)) := by
  apply V.pick (r:=fun i => Least T (u i) (zone T (u i)) (ranks T (u i)) L (v i)) (V.const _)
  apply D.and (variableEligible T a.up b.up (V.last C))
  apply D.all
  exact (variableEligible T a.up.up b.up.up (V.last C.up)).imp
    ((((V.const L).rd (V.last C.up)).mem ((V.const L).rd (V.last C).up)).neg)

theorem stable (T : Tree M) (H : M.obj) :
    ∃ B F, Stable T H False B F (zone T H) (ranks T H) := by
  obtain ⟨B,F,X,G,r⟩ := attractor T H False
  have e : zone T H = X := by
    apply M.ext
    intro h
    rw [zone,Chart.part_spec (wonD T H False (V.root M)),r.region]
    exact ⟨And.right,fun t => ⟨t.node,t⟩⟩
  have g : ranks T H = G := by
    have y := draw_spec T.nodes (Reachability.rankD T H False (V.root M))
    have a : Maps M T.nodes B (ranks T H) := y.maps (fun h x => by
      change M.mem (rank T H False h) B
      rw [← r.value _ x]
      exact r.graph.2 h x)
    exact a.ext r.graph (fun h x => (y.get x).trans (r.value h x).symm)
  rw [e,g]
  exact ⟨B,F,r⟩

theorem advance_spec (o : Zero.Ordered T L) (a : M.mem h T.nodes) (r : Turn False (depth T h)) :
    Eligible T H (zone T H) (ranks T H) h (advance T L H h) := by
  obtain ⟨_,_,d⟩ := stable T H
  obtain ⟨_,e,b,i⟩ := o
  exact (move_spec e b i (d.available a r)).1

end IU8111DC.TreeGame.Challenge.One
