import IU881MatchConsumer
/-! A vertical conflict in the rigidity argument gives a counterexample
to the same random-vector statement already needed for cancellation. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}
variable {I J a b σ F c d j₀ i₀ j₁ : M.obj}


def singletonList (x : Real M) :=
  graphOn M (S (0 : N M)).v (fun _ => x.v)

theorem singleton_ok (x : Real M) :
    lists M (S (0 : N M)).v (singletonList x) :=
  ⟨.inr (S (0 : N M)).ok,maps_graph (V.const _) fun _ _ =>
    (M.power_spec _ _).mpr x.sub⟩

theorem only_index {i : M.obj} (h : M.mem i (S (0 : N M)).v) :
    i = (0 : N M).v := by
  rcases (tag_mem (M:=M)).mp h with a|b
  · exact (M.empty_spec _ a).elim
  · exact b

theorem singleton_read (x z : Real M) :
    read M (vector M (S (0 : N M)).v (singletonList x) z) (0 : N M).v =
      degree (join x (row M z 0)) := by
  have h : M.mem (0 : N M).v (S (0 : N M)).v := next _
  rw [vector_get _ _ h,asN_v,singletonList,rd_graph (V.const _) h,view_eq]

theorem slice_to_loss (pr : ¬ Fair M (fun _ => False)) (h : BadSlice M) :
    lostRow M := by
  obtain ⟨K,G,x,hK,_,c,v⟩ := h
  let I := (S (0 : N M)).v
  let a := singletonList x
  let t := fun w => read M K (read M w (0 : N M).v)
  have dt : V (base M) t := (V.const _).rd ((V.root _).rd (V.const _))
  have m := maps_graph (X:=vectors M I) (Y:=degrees M) dt
    (fun w hw => hK.2 _ (((mem_vectors _ _).mp hw).2 _ (next (0 : N M))))
  let H := graphOn M (vectors M I) t
  have e (z : Real M) :
      read M H (vector M I a z) = read M K (degree (join x (row M z 0))) := by
    unfold H
    rw [rd_graph dt (vector_in _ _ _)]
    unfold t a I
    rw [singleton_read]
  refine ⟨I,a,H,singleton_ok x,m,fun d u => ?_,fun i hi u => ?_⟩
  · apply v d
    apply row_test 0
    exact u.mono (fun z hz => by rwa [e] at hz)
  · obtain rfl := only_index (M:=M) hi
    have w : Fair M (fun r =>
        below M (degree (join x r)) (read M K (degree (join x r)))) := by
      apply row_test 0
      apply u.mono; intro z hz
      rw [e] at hz
      unfold a I at hz
      rwa [singleton_read] at hz
    exact pr ((c.inter w).mono fun _ q => q.1.1 q.2)

theorem rigidity_obstruction (ad : AD M) {I a : M.obj} (bad : ¬ rigidity M I a) :
    lostRow M ∨ BadSections M := by
  have pr : ¬ Fair M (fun _ => False) :=
    fun e => bad (fun _ u _ ge => (no_false_from_U u ge e).elim)
  exact (rigidity_failure ad bad).elim Or.inr (fun h => .inl (slice_to_loss pr h))

theorem remaining_tests (M : Model.{u}) (bad : ¬ Printed M) :
    AD M ∧ ¬ Fair M (fun _ => False) ∧
      (lostRow M ∨ newConstant M ∨ commonLower M ∨ BadSections M) := by
  obtain ⟨ad,pr,h⟩ := necessary_failure M bad
  refine ⟨ad,pr,?_⟩
  rcases h with m|s|v
  · rcases analyze_missing ad m with l|n|u
    · exact .inl l
    · exact .inr (.inl n)
    · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr s))
  · exact .inl (slice_to_loss pr v)

end IU881.Shift
