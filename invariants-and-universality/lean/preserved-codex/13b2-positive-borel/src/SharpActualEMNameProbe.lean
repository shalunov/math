import SharpActualEMNamedGrammar
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}


theorem sharpEMRealizingLevel.name_domain (low : sharpEMRealizingLevel V A γ σ τ L M i u U)
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P (w 0))
    (g : SharpEMGrammarAt V A w r) :
    SharpEMNameDomain V A w U := by
  obtain ⟨_,_,_,_,f⟩ := low.cut
  obtain ⟨gi,iu,_,au,_⟩ := low.height
  obtain ⟨_,_,_,_,_,_,_,_,rows⟩ := low
  have level := sharp_actual_em_order_last f.1.2
  obtain ⟨tr,_,sub,_⟩ := sharp_actual_em_history_mark rows.1.2.1 f.1.1
    (f.1.1.1 _ iu _ gi) level
  have wu := sub _ rows.2.2.1
  exact ⟨tr,sharp_actual_em_limit_closure f.1.1 rows.2.1 level wu,au,wu,
    sharp_actual_em_limit_slots f.1.1 rows.2.1 level wu au p stock g⟩

theorem sharpEMRealizingLevel.mark_row (low : sharpEMRealizingLevel V A γ σ τ L M i u U)
    (high : sharpEMRealizingLevel V A γ σ τ L M j t X) (p : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) (push A (V.env A)) p ↔
      sharpClassSat V.mem (fun z => V.mem z X) (push A (V.env A)) p := by
  obtain ⟨c,read⟩ := sharp_actual_em_shared_type V (sharpRename (fun _ => 0) p)
  have test (i u U) (low : sharpEMRealizingLevel V A γ σ τ L M i u U) :
      V.mem c σ ↔ sharpClassSat V.mem (fun z => V.mem z U) (push A (V.env A)) p := by
    obtain ⟨_,g,_,_,_,_,_,_,rows⟩ := low
    obtain ⟨_,_,_,_,f,h,ty⟩ := rows.1.2.2.1
    have e : sharpExternalEnv V g ∘ (fun _ => 0) = push A (V.env A) := by
      have z : sharpExternalEnv V g 0 = A := map_at h.1 h.2.1
      funext n
      cases n <;> exact z
    rw [read _ _ _ _ _ _ _ f.2 h.1 ty,sharp_actual_em_rename_sat,e]
  exact (test _ _ _ low).symm.trans (test _ _ _ high)

/-- A realization of the very same word inherits the full marked
condensation probe from the adherent cap. No elementarity at the
low realization has been presumed. -/
theorem sharpEMRealizingLevel.probe (low : sharpEMRealizingLevel V A γ σ τ L M i u U)
    (high : sharpEMRealizingLevel V A γ σ τ L M j t X)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (ht : sharpEMAdherent V H t) (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (g : SharpEMGrammarAt V A w r) :
    sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe := by
  obtain ⟨_,_,_,_,f⟩ := high.cut
  have og : V.Ordinal γ ∧ V.sub A γ := by
    obtain ⟨_,_,_,_,_,_,_,_,rows⟩ := high
    exact ⟨rows.1.1,rows.1.2.1⟩
  have probe := (sharp_actual_em_level_probe og.1 og.2 tail ht
    (sharp_actual_em_order_last f.1.2) p stock g).2.2
  have hn := sharp_actual_em_named_grammar p stock g
  obtain ⟨φ,hφ⟩ := sharp_actual_em_substitute_one
    (sharpRename (fun i => i+1) sharpEMCondensationProbe) hn
  have test (Y) (d : SharpEMNameDomain V A w Y) :
      sharpClassSat V.mem (fun z => V.mem z Y) (push A (V.env A)) φ ↔
      sharpClassSat V.mem (fun z => V.mem z Y) w sharpEMCondensationProbe := by
    rw [hφ _ d _ d.mark,sharp_actual_em_rename_sat]
    rfl
  exact (test _ (low.name_domain p stock g)).mp ((low.mark_row high φ).mpr
    ((test _ (high.name_domain p stock g)).mpr probe))

end IU13B2.Dyadic.InternalTree.Loom
