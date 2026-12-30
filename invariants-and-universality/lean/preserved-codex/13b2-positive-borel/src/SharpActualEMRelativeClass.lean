import SharpActualEMInnerLevel
import SharpActualEMInnerLimits
import SharpActualEMClassSlotsSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A B β K x : V.obj} {v : Nat → V.obj} {J : V.obj → Prop}

theorem sharp_actual_em_relative_parameters (ob : V.Ordinal β) (bb : V.sub B β)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β)
    (ac : sharpLiteralConstructible V B A) :
    ∃ (v : Nat → V.obj), ∃ P K, V.Product V.omega V.omega P ∧
      sharpEMPaddedCodes V P (v 0) ∧ SharpEMGrammarAt V A v K ∧
      (∀ n, sharpLiteralConstructible V B (v n)) ∧ sharpLiteralConstructible V B K := by
  obtain ⟨w,P,k,p,stock,G,wc,kc⟩ := sharp_actual_em_inner_parameters ob bb tail
  let v (n : Nat) := if n = 8 then A else w n
  refine ⟨v,P,k,p,stock,⟨G.omega,G.zero,rfl,?_,G.codes,G.el,G.er,G.ml,G.mr,G.mk,
    G.fl,G.fr,G.body,G.rank,G.lower⟩,?_,kc⟩
  · intro n
    unfold v
    rw [ite_eq_right (by omega : n+12 ≠ 8)]
    exact G.tail n
  · intro n
    unfold v
    split
    · exact ac
    · exact wc n

theorem sharp_actual_em_relative_class (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V B (v n)) (kc : sharpLiteralConstructible V B K)
    (xc : sharpLiteralConstructible V B x) :
    sharpClassSat V.mem (sharpLiteralConstructible V B) (push x v) sharpFActualNewL ↔
      sharpLiteralConstructible V A x := by
  let I := sharpLiteralConstructible V B
  have Z := sharp_actual_em_inner_zf V B
  let w := v
  let s := push x w
  have sc := sharp_inner_env_push vc xc
  let t (a F y : V.obj) := push y (push F (push a s))
  have read (a F y : V.obj) (ao : V.Ordinal a) (fc : I F) :
      sharpClassSat V.mem I (t a F y) (sharpRename sharpLHistorySlots sharpFNewHistory) ↔
        relativeHistory V (sharpMarkedDefBase V A) a F := by
    have eq : t a F y ∘ sharpLHistorySlots = push F (push a w) := by
      funext n
      rcases n with _|_|n <;> rfl
    rw [sharp_class_rename,eq]
    exact sharp_actual_em_inner_history G vc kc ao fc
  have edge (a F y : V.obj) (ai : I a) (fi : I F) (yi : I y) :
      sharpClassSat V.mem I (t a F y) (sharpBAtPair 1 2 0).compile ↔ V.atPair F a y :=
    ((sharpBAtPair 1 2 0).absolute I Z.transitive _
      (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push sc ai) fi) yi)).trans
      (sharp_bat_pair_sat _ _ _ _)
  unfold sharpFActualNewL
  simp only [sharp_sat_exist_class,sharp_sat_and_class]
  exact ⟨fun ⟨a,ai,ast,F,fi,y,yi,fh,row,xy⟩ => by
    have ao := (sharp_inner_ordinal_absolute Z ai s).mp ast
    exact ⟨a,y,ao,⟨F,(read a F y ao fi).mp fh,(edge a F y ai fi yi).mp row⟩,xy⟩,
    fun ⟨a,y,ao,⟨F,fh,row⟩,xy⟩ => by
      have ai := Z.ordinals a ao
      have fi := sharp_actual_em_inner_graph G vc kc ao fh
      have yi := (sharp_inner_graph_fields Z fi row).2
      exact ⟨a,ai,(sharp_inner_ordinal_absolute Z ai s).mpr ao,F,fi,y,yi,
        (read a F y ao fi).mpr fh,(edge a F y ai fi yi).mpr row,xy⟩⟩


/-- This relative class is the ambient one on all objects. The only
free set in its defining formula is the new mark itself. -/
theorem sharp_actual_em_relative_definition (ob : V.Ordinal β) (bb : V.sub B β)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β)
    (ac : sharpLiteralConstructible V B A) :
    (∃ ψ : Formula, ∀ z, sharpLiteralConstructible V B z →
      (sharpClassSat V.mem (sharpLiteralConstructible V B) (push z (V.env A)) ψ ↔
        sharpLiteralConstructible V A z)) ∧
    ∀ z, sharpLiteralConstructible V A z → sharpLiteralConstructible V B z := by
  obtain ⟨v,P,k,p,stock,G,vc,kc⟩ := sharp_actual_em_relative_parameters ob bb tail ac
  obtain ⟨φ,read⟩ := sharp_actual_em_class_slots_in p stock G vc 1 1 sharpFActualNewL
  have Z := sharp_actual_em_inner_zf V B
  refine ⟨⟨φ,fun z zc => ?_⟩,?_⟩
  · refine (read _ (sharp_inner_env_push (fun _ => ac) zc) rfl).trans ?_
    have env : (fun n => if n < 1 then push z (fun _ => A) n else v (n-1)) = push z v := by
      funext n
      cases n <;> rfl
    rw [env]
    exact sharp_actual_em_relative_class G vc kc zc
  · rintro z ⟨a,y,oa,⟨F,h,row⟩,zy⟩
    have fc := sharp_actual_em_inner_graph G vc kc oa h
    exact Z.transitive _ _ (sharp_inner_graph_fields Z fc row).2 zy
end IU13B2.Dyadic.InternalTree.Loom
