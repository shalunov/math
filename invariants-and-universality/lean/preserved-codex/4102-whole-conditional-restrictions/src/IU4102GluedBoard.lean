import IU4102RosterArray

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}
theorem GluedChart.asBoard (H : IU4102.ZF M.obj) (hw : IU4102.omega M.omega) (ha : IU4102.ord a)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega a I z o e N₀)
    (raw : PhysicalChart M.omega a I z o N₀ X h)
    (ka : M.mem k a) (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (zz : IU4102.void z₀) (za : M.mem z₀ a)
    (lay : BottomLayout M.omega k c₀ c₁ f g)
    (full : OpenTypedChart M.omega a I z o N₀ X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (chart : GluedChart M.omega z₀ f g V₀ V₁ p) :
    ∃ q, BoardMap M q ∧ ∀ r B, IU4102.val p r B → IU4102.val q r (rosterArray B) := by
  obtain ⟨U,spec⟩ := IU4103.graphSpace H M.omega M.omega
  let q := graphSet U (fun r => rosterArray (read M p r))
  obtain ⟨gq,eq⟩ := built_graph U (P := ArrayOn M M.omega)
    (rosterArray_code ((V.const p).rd (V.root M))) (fun _ _ => (rosterArray_spec _).1)
  have univ : IU4102.el U = RealStream M.omega := funext fun x => propext (spec x)
  rw [univ] at gq
  have link (r B : M.obj) (rb : IU4102.val p r B) : IU4102.val q r (rosterArray B) :=
    (eq _ _).mpr ⟨(spec r).mpr (IU4103.typed chart.fn rb).1,by rw [read_old chart.fn rb]⟩
  refine ⟨q,⟨gq,?_,?_⟩,link⟩
  · intro s x sx n d
    obtain ⟨b,bw,keep⟩ := chart.continuous H hw num bank zz za lay full n.ok d.ok
    refine ⟨⟨b,bw⟩,?_⟩
    intro t y ty st
    obtain ⟨B,sb⟩ := IU4103.total chart.fn (IU4103.typed gq sx).1
    obtain ⟨T,tt⟩ := IU4103.total chart.fn (IU4103.typed gq ty).1
    rw [IU4103.unique gq sx (link _ _ sb),IU4103.unique gq ty (link _ _ tt)]
    exact (rosterArray_cylinder H (IU4103.typed chart.fn sb).2 (IU4103.typed chart.fn tt).2 _
      (bounded_nat n) d).mpr (keep _ _ _ _ sb tt st)
  intro s x sx d
  obtain ⟨b,bw,act⟩ := chart.openStrips H hw ha num bank raw ka ki ij zz za lay full d.ok
  refine ⟨⟨b,bw⟩,?_⟩
  intro y ay near
  obtain ⟨B,sb⟩ := IU4103.total chart.fn (IU4103.typed gq sx).1
  obtain ⟨T,gt,rfl⟩ := rosterArray_onto ay
  rw [IU4103.unique gq sx (link _ _ sb)] at near
  obtain ⟨t,tt,st⟩ := act _ _ _ sb gt
    ((rosterArray_cylinder H (IU4103.typed chart.fn sb).2 gt _ (fun _ h => h) ⟨b,bw⟩).mp near)
  exact ⟨t,link _ _ tt,st⟩

#print axioms GluedChart.asBoard
end IU4102.Native
