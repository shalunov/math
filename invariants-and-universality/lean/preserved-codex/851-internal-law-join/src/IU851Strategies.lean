import IU851Machine
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

/-- The graph of responses to all internal opponent columns. -/
theorem strategy {s : Fn M} (hs : Inside s) (t : Prop) :
    ∃ g, IU845.Strategy M.omega g t ∧
      ∀ x y, IU845.At g x y → Graph (val M x) x ∧ Graph (ans s t (val M x)) y := by
  let B := M.power (M.power (M.power M.omega))
  obtain ⟨X,h⟩ := sep B (D.graph (FnV.rd (V.root M)) (V.root M))
  have pc (x : M.obj) : M.mem x X ↔ Graph (val M x) x :=
    (h x).trans ⟨And.right,fun e => ⟨table_bound e,e⟩⟩
  let r := fun x => graphOf (ans s t (val M x))
  have v : V (base M) r := (ansD t hs (FnV.rd (V.root M))).graph
  obtain ⟨g,p⟩ := IU823FO.replace X ((V.root M).ord v)
  have e (x : M.obj) (a : M.mem x X) : read M g x = r x :=
    graph_read (P:=fun z => M.mem z X) (g:=r) p a rfl
  have d : IU845.Graph g (IU845.Plays M.omega) (IU845.Plays M.omega) := by
    apply exact_graph.mpr
    constructor
    · intro z
      rw [p]
      apply exists_congr
      intro x
      rw [plays,←pc]
      exact and_congr_right fun a => by rw [e x a]
    · intro x a
      have i := plays.mp a
      rw [e _ ((pc _).mpr i),plays]
      have q := (answer_internal t hs (show Inside (val M x) from ⟨_,i⟩)).graph
      exact q.fun_eq.symm ▸ q
  have link (x y) (u : IU845.At g x y) :
      Graph (val M x) x ∧ Graph (ans s t (val M x)) y := by
    have a := plays.mp (typed d u).1
    have b := (typed d u).2.2.symm.trans (e _ ((pc x).mpr a))
    exact ⟨a,b.symm ▸ (answer_internal t hs (show Inside (val M x) from ⟨_,a⟩)).graph⟩
  refine ⟨g,⟨d,?_⟩,link⟩
  intro x y a b i u w k h j
  let n : N M := ⟨i,k⟩
  have xx := (typed d u).1
  have yy := (typed d w).1
  apply (move_eq (typed d u).2.1 (typed d w).2.1 n).mpr
  rw [(link _ _ u).2.fun_eq,(link _ _ w).2.fun_eq]
  exact answer_causal t hs ⟨_,(link _ _ u).1⟩ ⟨_,(link _ _ w).1⟩ n
    (fun m l => (move_eq xx yy m).mp (h m.v l))
    (j.imp_right (move_eq xx yy n).mp)

theorem payoff {p q : Fn M} {a b W : M.obj} (u : Graph p a) (v : Graph q b) :
    (∃ z, pairPlay p q z ∧ M.mem z W) ↔ IU845.At W a b := by
  rw [edge845]
  constructor
  · rintro ⟨_,⟨_,_,s,t,rfl⟩,h⟩
    rwa [s.eq u,t.eq v] at h
  · exact fun h => ⟨_,⟨_,_,u,v,rfl⟩,h⟩

/-- Every internal payoff, including nonstandard plays. -/
theorem ad845 (ad : AD M) : IU845.AD M.omega := by
  intro W w
  have dom : ∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z := by
    intro z hz
    obtain ⟨x,y,a,b,o⟩ := w z hz
    exact ⟨_,_,x,y,plays.mp a,plays.mp b,(op845 _ _ _).mp o⟩
  rcases ad W dom with ⟨s,hs,won⟩ | ⟨s,hs,won⟩
  · obtain ⟨g,hg,u⟩ := strategy hs True
    refine .inl ⟨g,hg,fun y x h => ?_⟩
    obtain ⟨a,b⟩ := u y x h
    have hy : Inside (val M y) := ⟨_,a⟩
    apply (payoff b a).mp
    exact (won _ _ ⟨_,b⟩ hy (fun n => by
      simpa only [ite_true] using answer_first hs hy n)).mpr trivial
  · obtain ⟨g,hg,u⟩ := strategy hs False
    refine .inr ⟨g,hg,fun x y h e => ?_⟩
    obtain ⟨a,b⟩ := u x y h
    have hx : Inside (val M x) := ⟨_,a⟩
    exact (won _ _ hx ⟨_,b⟩ (fun n => by
      simpa only [ite_false] using answer_second hs hx n)).mp ((payoff a b).mpr e)

end IU851.Join
