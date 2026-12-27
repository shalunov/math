import IU863Readout
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4200
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}


open Readout

/-- An internal game-base relation. The second real writes both answers
to each bit question so that both values are positively witnessed. -/
def answers (M : Model.{u}) (R z : M.obj) :=
  ∃ a y s : Real M, z = M.ordered a.v y.v ∧ EvalAt M R s a ∧ Signals s y

theorem answers_def (M : Model.{u}) (R : M.obj) : D (base M) (answers M R) := by
  unfold answers EvalAt EventuallyAt Cone test Sets.atPair
  repeat' first | with_reducible apply signalsD | with_reducible apply D.allR |
    with_reducible apply RV.join | with_reducible apply V.degree | fo5

theorem answers_total (ad : AD M) (R : M.obj) :
    ∃ G, Typed M G ∧ Total M G ∧ ∀ a y : Real M, Rel G a y →
      ∃ s, EvalAt M R s a ∧ Signals s y := by
  let B := M.power M.omega
  obtain ⟨G,g⟩ := sep (M.power (M.power B)) (answers_def M R)
  refine ⟨G,?_,?_,?_⟩
  · intro z h
    obtain ⟨a,y,_,e,_⟩ := ((g _).mp h).2
    exact ⟨a,y,e⟩
  · intro a
    obtain ⟨s,hs⟩ := pointwise ad R a
    obtain ⟨y,v⟩ := signals_exists s
    exact ⟨y,(g _).mpr ⟨IU863.pair_bound (M:=M) ((M.power_spec _ _).mpr a.sub)
      ((M.power_spec _ _).mpr y.sub),a,y,s,rfl,hs,v⟩⟩
  · intro a y p
    obtain ⟨b,z,s,e,u⟩ := ((g _).mp p).2
    obtain ⟨x,w⟩ := op_inj (M:=M) e
    rw [Real.ext x,Real.ext w]
    exact ⟨s,u⟩

/-- Same-model diagonal evaluation for the dyadic law on degree-pair
tests. The index T contains all lookup tables, independent of the input.
Only the piece number is hardwired in the relative computation. -/
theorem stable_dyadic (ad : AD M) (R : M.obj) : IU863.Stable M R := by
  obtain ⟨G,_,hG,decode⟩ := answers_total ad R
  obtain ⟨B,b⟩ := best_pieces ad G
  obtain ⟨H,h⟩ := choose_bits ad (fun i => (b i).1)
  obtain ⟨T,t⟩ := index_exists M H
  refine ⟨T,Kraft.thin_ae (fun k => (thin_residual ad hG b k).sub ?_)⟩
  intro r bad i
  apply Classical.byContradiction
  intro ni
  obtain ⟨y,v,d⟩ := h i r ni
  obtain ⟨s,hs,e⟩ := decode _ _ v
  apply bad
  intro a ha
  exact hs a (join_le ((compute_piece t e d).trans ha) ((join_r _ _).trans ha))

variable {f : Real M → M.obj}

/-- Pushforward equality on each internal test for the one specified
degree-pair map. This involves no sequence of independent factors. -/
theorem prescribed_pair (ad : AD M) (ht : DegreeValued f) (hp : Push f) (R : M.obj) :
    Cone (PairAt f R) ↔ AE (fun r => EventuallyAt M R (degree r)) :=
  pair_test_reduction ht hp (stable_dyadic ad R)

theorem noncomputation (ad : AD M) (hf : DMap f) (ht : DegreeValued f) (hp : Push f) :
    Cone (Failure f) := by
  obtain ⟨R,off⟩ := off_graph_exists hf
  exact off_graph_failure hf off ((prescribed_pair ad ht hp R).mpr (off_graph_full ht hp off))

/-- The first printed conclusion, in fact for every input base. -/
theorem inverse_fibers_nonempty (ad : AD M) (hf : DMap f) (ht : DegreeValued f)
    (hp : Push f) (b : Real M) :
    ∃ c, AE (fun r => ∀ y, TLe (join c r) y → ∃ x, Fiber f b r y x) := by
  obtain ⟨R,u⟩ := restricted_exists hf b
  exact restricted_uniform ht hp u (stable_dyadic ad R)

theorem remaining_obstruction (M : Model.{u}) (bad : ¬ IU863.Printed M) :
    AD M ∧ ∃ f : Real M → M.obj, DMap f ∧ DegreeValued f ∧ Push f ∧
      Cone (Failure f) ∧ FiniteObstruction f := by
  obtain ⟨ad,f,hf,ht,hp,h⟩ := counterexample_reduction M bad
  refine ⟨ad,f,hf,ht,hp,noncomputation ad hf ht hp,h.resolve_left ?_⟩
  rintro ⟨R,_,_,u⟩
  exact u (stable_dyadic ad R)

end IU863
end
