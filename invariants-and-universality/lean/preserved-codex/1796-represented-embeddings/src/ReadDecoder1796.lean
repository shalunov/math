import ApproximateImages1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

def decodeSum {n : ℕ} (b : Selector.Row.{u}) (q : ℚ) (P : Fin n → Choice.{u}) : C.{u} :=
  ⨆ x : Fin n → Label.{u}, (⨅ i, (P i).piece (x i)) ⊓ (b (∑ i, addr (x i)) q)ᶜ

theorem reduce_sum {n : ℕ} (b : Selector.Row.{u}) (q : ℚ) (P : Fin n → Choice.{u})
    (i : Fin n → Label.{u}) (v : ∀ t, G.holds ((P t).piece (i t))) :
    G.holds (decodeSum b q P) ↔ G.holds (b (∑ t, addr (i t)) q)ᶜ := by
  have z : G.holds (⨅ t, (P t).piece (i t)) :=
    G.mono (le_iInf fun t => iInf_le _ (ULift.up.{u} t))
      (G.finite (fun t : ULift.{u} (Fin n) => (P t.down).piece (i t.down)) (fun t => v t.down))
  refine ⟨fun d => G.mono ?_ (G.meet z d),fun d => G.mono (le_iSup_of_le i le_rfl)
    (G.meet z d)⟩
  unfold decodeSum
  rw [inf_iSup_eq]
  refine iSup_le fun x => ?_
  by_cases h : i = x
  · subst x
    exact inf_le_right.trans inf_le_right
  obtain ⟨t,ne⟩ := Function.ne_iff.mp h
  exact (((P t).apart ne).mono (iInf_le _ t) (inf_le_left.trans (iInf_le _ t))).le_bot.trans bot_le

def Decodes (G : Generic M C.{u}) : Prop :=
  ∀ b : Selector.Row.{u}, Has M b → ∀ (h : Selector.Closed M) (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℚ E] (π : Selector.carrier h →ₗ[ℚ] E)
    (Q : IU1796.Presentation G Label.{u} E), Form h G b π → Presented h b π Q →
    ∀ (n : ℕ) (q : ℚ) (P : Fin n → Choice.{u}) (i : Fin n → Trace M Label.{u}),
      (∀ t, G.holds ((P t).piece (i t).val)) →
      (G.holds (decodeSum b q P) ↔ ‖∑ t, Q.atLabel (i t)‖ ≤ (q : ℝ))

theorem decodes : ∀ᶠ M in club, ∀ G : Generic M C.{u}, Decodes G := by
  have r (b : Selector.Row.{u}) (x : Vec.{u}) (q : ℚ) := (Truth.atom (b x q)).neg
  unfold Truth at r
  filter_upwards [diagonalS fun b => diagonalS fun x => countably (r b x)]
    with M v G b hb h E _ _ π Q f p n q P i z
  let y := ∑ t, labels h (i t)
  have e : y.val = ∑ t, addr (i t).val := by unfold y; rw [Submodule.coe_sum]; rfl
  rw [reduce_sum b q P (fun t => (i t).val) z,← e,v _ hb _ y.property q G,f.2,not_lt]
  simp only [IU1796.Presentation.atLabel,p.1,y,map_sum]
  have eq (z : Fin n → E) : ((∑ t, z t : E) : Completion E) = ∑ t, (z t : Completion E) :=
    map_sum (Completion.toCompl (α := E)) z _
  rw [← Completion.norm_coe (∑ t, π (labels h (i t))),eq]

end IU1796.WordHost
