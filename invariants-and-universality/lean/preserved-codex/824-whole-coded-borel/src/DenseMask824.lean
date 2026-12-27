import OptSelect824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets) {p : M.obj}

noncomputable def playDiagonal (M : Model.{u}) : Chart.Continuous (plays M) (plays M) where
  map := fun x => (x.1,x.1)
  raw := fun z => M.ordered (firstObj M z) (firstObj M z)
  defn := fun v => (fstD v).ord (fstD v)
  correct := by
    intro p
    change M.ordered (firstObj M (M.ordered _ _)) (firstObj M (M.ordered _ _)) = _
    rw [fst_pair]
    rfl
  mod := fun _ n => ⟨n,fun _ e => ⟨e.1,e.1⟩⟩

include h
theorem event_envelope (dc : DC M) (c : code M.toSets p) (k : N M) :
    ∃ U : Real M, (∀ a : Real M, event M.toSets p (binary a) → OpenAt U 0 a) ∧
      Thin (fun a => OpenAt U 0 a ∧ ¬event M.toSets p (binary a)) k := by
  let P := fun (a _ : Real M) => event M.toSets p (binary a)
  have b := (playDiagonal M).preimage (play_borel h c)
  obtain ⟨r,d,_,l⟩ := IU8111DC.Project.borel_projection (P:=P) dc b
  obtain ⟨G,E,u,v,w⟩ := envelopes (dc_choice dc) r k
  refine ⟨entry M G (IU8111DC.nilW M),fun a e => v _ a ((l a).mpr ⟨a,e⟩),E,u,?_⟩
  rintro a ⟨g,z⟩
  apply Classical.byContradiction
  intro o
  exact z (IU8111DC.Project.sound (P:=P) d (traceIn G a) (correct_near g (w a o)).1)

/-- One model-natural number codes the finite mask. The two errors are
covered by an open of budget 2^(-k) at every internal precision k. -/
theorem event_mask (dc : DC M) (c : code M.toSets p) (k : N M) :
    ∃ t : N M, Thin (fun a => ¬(event M.toSets p (binary a) ↔ Banned t a)) k ∧
      ∃ n, Local n (Banned t) := by
  obtain ⟨U,w,l⟩ := event_envelope h dc c (S k)
  obtain ⟨m,E,b,v⟩ := truncate_open U (S k)
  obtain ⟨t,e⟩ := exact_mask (stageR U 0 m) m
  have d := e.bans (stageL U 0 m)
  have f : Thin (OpenAt E (S k)) (S k) := ⟨E,b,fun _ => id⟩
  refine ⟨t,(l.either f).sub ?_,m,fun a y g i => (d y).mpr (stageL _ _ _ a y g ((d a).mp i))⟩
  intro a ne
  by_cases p' : event M.toSets p (binary a)
  · exact .inr ((v _ (w a p')).resolve_left (fun r => ne (iff_of_true p' ((d a).mpr r))))
  have a' := Classical.byContradiction (fun z => ne (iff_of_false p' z))
  exact .inl ⟨stage_open _ ((d a).mp a'),p'⟩

theorem clopen_approximation (z : Relative.choice M.toSets) (c : code M.toSets p) (k : N M) :
    ∃ (q V : M.obj) (t n : N M), code M.toSets q ∧ smallOpen M.toSets V k.v ∧
      Local n (Banned t) ∧ (∀ a : Real M, event M.toSets q (binary a) ↔ Banned t a) ∧
      ∀ x, real M.toSets x → ¬openCover M.toSets V x → (event M.toSets p x ↔ event M.toSets q x) := by
  obtain ⟨t,⟨E,b,g⟩,n,u⟩ := event_mask h (dc_of_choice (M:=M) z) c k
  obtain ⟨V,v,e⟩ := move_open_bound h b
  obtain ⟨q,cq,f⟩ := donor_open_event h (finiteOpen t) 0
  have d (a : Real M) := (f a).trans (finiteOpen_eq _ _ _)
  refine ⟨q,V,t,n,cq,v,u,d,?_⟩
  intro x rx
  have a : binary (streamReal M x) = x := graph_streamReal (M:=M) h rx
  rw [← a]
  unfold binary
  rw [e,d]
  exact fun r => Classical.byContradiction fun y => r (g _ y)
end Brief824.Degree
