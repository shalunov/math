import PlayCodeNode824

/-! The actual binary membership code gives one Borel code on the public
play chart. At each internal induction step all the child events form a
definable sequence. No external well-foundedness of model naturals is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {q X : M.obj}

namespace PlayCode
include h

theorem order (cp : code M.toSets q) :
    InductiveOrder (fun i j : N M => edge M.toSets q i.v j.v) := by
  intro B s j
  apply Classical.byContradiction
  intro u
  obtain ⟨Y,e⟩ := sep M.omega ((V.root M).mem (V.const B)).neg
  obtain ⟨t,a,g⟩ := cp.2 Y (fun _ m => ((e _).mp m).1)
    (h.ne_empty ((e j.v).mpr ⟨j.ok,u⟩))
  obtain ⟨nt,b⟩ := (e _).mp a
  exact b (s ⟨t,nt⟩ fun k l =>
    Classical.byContradiction fun w => g _ ((e _).mpr ⟨k.ok,w⟩) l)

theorem visible_step (cp : code M.toSets q) (σ : (plays M).Sigma X) (i : N M)
    (ih : ∀ j : N M, edge M.toSets q i.v j.v → Visible X (node M q j)) :
    Visible X (node M q i) := by
  obtain ⟨a,k,t⟩ := Address.address h _ i.ok
  by_cases l : M.mem a M.two
  · apply visible_open σ (nodeD h cp (Num.const _) (V.root M))
    intro p m
    change Plays M at p
    let n : N M := ⟨k,t.2.1⟩
    refine ⟨S n,?_⟩
    intro r v
    change Plays M at r
    rcases h.bool_choice l with rfl|rfl
    · rw [leaf_second h cp t,second_addr] at m ⊢
      change (bit (tape r.2.val) n).v = _
      rw [r.2.2.bit_tape,← v.2 n (next n),← p.2.2.bit_tape]
      exact m
    rw [leaf_first h cp t,first_addr] at m ⊢
    change (bit (tape r.1.val) n).v = _
    rw [r.1.2.bit_tape,← v.1 n (next n),← p.1.2.bit_tape]
    exact m
  have d : FamilyD (fun j z => edge M.toSets q i.v j.v → ¬ node M q j z) :=
    fun n v => (edgeD h cp (V.const _) n.v).imp (nodeD h cp n v).neg
  refine (visible_all σ d ?_).congr fun z => (nor_node h cp t l z).symm
  intro j
  by_cases w : edge M.toSets q i.v j.v
  · exact (visible_const σ _).imp σ ((ih j w).neg σ)
  exact (visible_const σ True).congr fun _ => iff_of_true trivial (fun c => (w c).elim)

theorem visible (cp : code M.toSets q) (σ : (plays M).Sigma X) (i : N M) :
    Visible X (node M q i) := by
  have d (j : N M) := nodeD h cp (Num.const j) (V.root M)
  refine ⟨d i,?_⟩
  apply (order h cp).induct (P:=fun j => M.mem (IU8111DC.event (node M q j)) X) _ _ i
  · unfold Internal
    apply V.mem _ (V.const X)
    apply eventD (T:=fun z => node M q (asN M z))
    exact nodeD h cp (Num.norm (V.root M)).up.up (V.last _)
  intro j ih
  exact (visible_step h cp σ j (fun k u => ⟨d k,ih k u⟩)).2

end PlayCode
include h

theorem play_borel (cp : code M.toSets q) :
    (plays M).Borel (fun p => I M.toSets q (graphOf (bit (tape p.2.val)))
      (graphOf (bit (tape p.1.val)))) := by
  intro X σ
  obtain ⟨a,t⟩ := Address.index_total h (Indexed.two h).property h.zero_nat
  let j : N M := ⟨a,t.2.2.1⟩
  have u := PlayCode.visible h cp σ j
  exact ⟨_,u.has,fun p => (event_at u.1 p).trans (PlayCode.output_node h cp (j:=j) t p)⟩

theorem play_code (dc : DC M) (cp : code M.toSets q) :
    ∃ r : Real M, IU8111DC.Reads r (fun p => I M.toSets q
      (graphOf (bit (tape p.2.val))) (graphOf (bit (tape p.1.val)))) :=
  IU8111DC.extract (playBasis M) dc (play_borel h cp)

end Brief824.Degree
