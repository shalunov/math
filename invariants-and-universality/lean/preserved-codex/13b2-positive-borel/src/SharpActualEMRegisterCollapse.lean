import SharpActualEMRegisterTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}
  {N Fix Codes Words WordStock Default : V.obj}

def sharpEMRegisterHistory (V : ZFCModel.{0}) (N U Fix Codes Words Dom Eval Default L Result : V.obj) : Prop :=
  relativeHistory V (sharpActualTotalRegisterStep V
    (sharpActualRegisterParameters V N U Fix Codes Words Dom Eval Default)) N L ∧
  V.atPair L N Result ∧ SharpEMRegisterRun V N U Fix Codes Words Dom Eval Default Result

/-- Evaluate independently on the two actual tables, using a newly
constructed history in each. This applies to the whole tape, including
limit positions. The mark and every ordinal through γ are fixed. -/
theorem sharp_actual_em_register_collapse
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (wo : sharpEMMinima V U O) (on : V.Ordinal N)
    (codes : V.Map Codes N G.C) (words : V.Map Words N WordStock)
    (fix : V.sub Fix H) (names : ∀ x, V.mem x Fix → V.mem x (V.succ γ) ∨ x = A)
    (dh : V.mem Default Fix)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K) :
    ∃ O' P' Plus' L Result L' Result', sharpEMMinima V T O' ∧
      (∀ x y, V.mem x H → V.mem y H →
        (V.atPair O' (V.app F x) (V.app F y) ↔ V.atPair O x y)) ∧
      SharpEMChoice V D' T O' R' P' Plus' ∧
      sharpEMRegisterHistory V N U Fix Codes Words P Plus Default L Result ∧
      sharpEMRegisterHistory V N T Fix Codes Words P' Plus' Default L' Result' ∧
      V.Map Result N H ∧ ∀ i, V.mem i N → V.app Result' i = V.app F (V.app Result i) := by
  have fixed (x : V.obj) (xf : V.mem x Fix) : V.app F x = x := by
    rcases names _ xf with h|rfl
    · rcases (V.mem_succ _ _).mp h with h|rfl
      · exact q.fixed _ h
      · exact q.bound
    · exact q.mark
  have fu : V.sub Fix U := fun x xf => q.hull.inside _ (fix _ xf)
  have ft : V.sub Fix T := fun x xf => fixed _ xf ▸ (q.map.2 _ (fix _ xf)).1
  obtain ⟨L,X,h,r,run⟩ := sharp_actual_em_register_run on codes words fu legal q.hull.choice.map (fu _ dh)
  obtain ⟨O',P',Plus',B,wo',agree,choice,brun,app⟩ :=
    sharp_actual_em_register_transport q wo on codes fix fixed (fix _ dh) legal run
  rw [fixed _ dh] at brun
  obtain ⟨L',X',h',r',run'⟩ := sharp_actual_em_register_run on codes words ft legal choice.map (ft _ dh)
  have common := sharp_actual_em_common_registers q.new q.new choice choice
    (fun _ _ _ _ => Iff.rfl) run' brun on (fun _ h => h) (fun _ h => h)
    (fun i hi => ⟨(codes.2 _ hi).1,rfl⟩) (fun _ _ => rfl) legal
  exact ⟨O',P',Plus',L,X,L',X',wo',agree,choice,⟨h,r,run⟩,⟨h',r',run'⟩,
    sharp_actual_em_register_closed run on fix (fix _ dh) legal q.hull.choice.map q.hull.closed,
    fun i hi => (common i hi).trans (app i hi)⟩

end IU13B2.Dyadic.InternalTree.Loom
