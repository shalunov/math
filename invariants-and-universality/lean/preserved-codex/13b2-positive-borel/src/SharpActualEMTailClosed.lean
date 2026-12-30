import SharpActualEMInnerPair
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A β γ i j K O C E S W Q D F T : V.obj} {J : V.obj → Prop}

/-- A *single* ordinary formula with no syntax parameters. It compares
all ambient internal truth, for all assignments to the earlier level. -/
theorem sharp_actual_em_tail_pair_formula {B : V.obj} (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ φ : Formula, ∀ b i j, V.Ordinal j → V.mem i j → V.mem b i →
      (sharpClassSat V.mem (sharpLiteralConstructible V A) (sharpEMPairEnv V A b i j) φ ↔
        sharpEMPairTest V A b i j) := by
  obtain ⟨v,p,k,prod,stock,G,vc,kc⟩ := sharp_actual_em_inner_parameters og ag tail
  obtain ⟨φ,read⟩ := sharp_actual_em_class_slots_substitution prod stock G vc 3 3 sharpEMInnerPairTest
  let ρ : Nat → Nat := fun n => if n < 3 then n + 1 else 0
  refine ⟨sharpRename ρ φ,fun b i j oj ij bi => ?_⟩
  have z := sharp_actual_em_inner_zf V A
  have oi := ord_mem oj ij
  have ac : sharpLiteralConstructible V A A := G.marked ▸ vc 8
  let s := sharpEMPairEnv V A b i j
  have sc : ∀ n, sharpLiteralConstructible V A (s n) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push
      (sharp_inner_env_push (fun _ => ac) (z.ordinals _ oj))
        (z.ordinals _ oi)) (z.ordinals _ (ord_mem oi bi))) ac
  refine (sharp_class_rename V.mem _ _ _ s).trans ((read _ (fun n => sc (ρ n)) rfl).trans ?_)
  have env : (fun n => if n < 3 then s (ρ n) else v (n-3)) = push b (push i (push j v)) := by
    funext n
    rcases n with _|_|_|n
    · rfl
    · rfl
    · rfl
    · simp only [show ¬ n + 1 + 1 + 1 < 3 by omega,ite_false,show n + 1 + 1 + 1 - 3 = n by omega]
      rfl
  rw [env]
  exact sharp_actual_em_inner_pair G vc kc oj ij bi

/-- Full closure on the original tail. No elementary-cut hypothesis
for the marked levels is used. The two actual marked evaluations can
have entirely different generation data. -/
theorem sharp_actual_em_tail_closed (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (G : SharpEMDecoder V) (ji : J i) (jj : J j) (ij : V.mem i j)
    (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A j W Q D F T) :
    sharpEMNegativeClosed G K W Q T := by
  obtain ⟨φ,read⟩ := sharp_actual_em_tail_pair_formula og ag tail
  have ord := fun x h => (tail.ord x h).1
  apply (sharp_actual_em_pair_bridge G ord tail.blocks f g ij (sharp_actual_em_inner_limits tail ji)).mpr
  intro b p q bi jp jq later' pq yes
  have bp := (ord _ jp).1 _ later' _ ((ord _ jj).1 _ ij _ bi)
  exact (read _ _ _ (ord _ jj) ij bi).mp
    ((sharp_actual_em_pair_inner ord tail.good bi ji jj jp jq ij later' pq φ).mpr
      ((read _ _ _ (ord _ jq) pq bp).mpr yes))

theorem sharp_actual_em_tail_internal (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (ji : J i) (jj : J j) (ij : V.mem i j)
    (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A j W Q D F T) :
    ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a) := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  exact (sharp_actual_em_negative_closed_iff G f g ij).mp
    (sharp_actual_em_tail_closed og ag tail G ji jj ij f g)
end IU13B2.Dyadic.InternalTree.Loom
