import SharpActualEMInnerStock
import SharpActualEMTailLimit
import SharpActualEMReceiverChain
import SharpActualEMLimitRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A β γ i : V.obj} {J : V.obj → Prop}

/-- The larger class contains the cut height even without a bound on A.
Elementarity would reflect a final successor back below that height. -/
theorem sharp_actual_em_inner_limits
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (ji : J i) : ¬ ∃ z, V.mem z i ∧ i = V.succ z := by
  obtain ⟨U,cut,_⟩ := tail.cuts i ji
  have oi := (tail.ord i ji).1
  exact sharp_actual_em_image_cut_limit oi (sharp_literal_constructible_all_ordinals V A oi) cut

/-- Reflect the existence of an inductive ordinal. Any such ordinal
in the transitive cut already contains or equals the ambient omega. -/
theorem sharp_actual_em_inner_cut_omega {I : V.obj → Prop} {U : V.obj}
    (Z : SharpActualInnerZF V I) (cut : imageCut V I (fun z => z = A) i U) :
    V.mem V.omega i := by
  obtain ⟨tr,mark,seg,elem⟩ := cut
  have au := mark _ rfl
  let s := V.env A
  have su (n : Nat) : V.mem (s n) U := au
  obtain ⟨wi,zw,step⟩ := Z.actual_omega
  have ord : sharpClassSat V.mem I (push V.omega s) sharpEMBoundedOrd := by
    intro no
    apply no (fun y _ z _ yw zy => V.omega_ord.1 y yw z zy)
    intro deny
    apply deny (fun y _ z _ w _ yw zy wz => V.omega_ord.2.1 y yw z zy w wz)
    intro y _ z _ yw zw' ne lt
    rcases V.omega_ord.2.2 _ _ yw zw' with eq|yz|zy
    · exact (ne eq).elim
    · exact (lt yz).elim
    exact zy
  have ind : sharpClassSat V.mem I (push V.omega s) sharpEMInductiveFormula := by
    intro no
    apply no
    · intro none
      apply none V.empty (Z.transitive _ _ wi zw)
      intro bad
      exact bad zw (fun z _ => V.laws.empty_spec z)
    intro x _ xw none
    obtain ⟨_,si,sw,st⟩ := step x xw
    apply none (V.succ x) si
    intro bad
    apply bad sw
    intro deny
    apply deny ((V.mem_succ _ _).mpr (.inr rfl))
    intro y yi fail
    apply fail (fun yx => (st y yi).mpr (.inl yx))
    intro ys ny
    exact ((st y yi).mp ys).elim (fun yx => (ny yx).elim) id
  let p := sharpFAnd sharpEMBoundedOrd sharpEMInductiveFormula
  have ex : sharpClassSat V.mem I s (sharpFEx p) :=
    (sharp_sat_exist_class _ _ _ _).mpr
      ⟨V.omega,wi,(sharp_sat_and_class _ _ _ _ _).mpr ⟨ord,ind⟩⟩
  obtain ⟨x,xu,h⟩ := (sharp_sat_exist_class _ _ _ _).mp ((elem.2 s su (sharpFEx p)).mpr ex)
  obtain ⟨ox,ix⟩ := (sharp_sat_and_class _ _ _ _ _).mp h
  have xo := (sharp_em_bounded_ord_truth tr xu s).mp ox
  have sub := V.laws.infinity.2 _ ((sharp_actual_em_inductive_formula tr xu s).mp ix)
  apply (seg _ V.omega_ord).mp
  exact (sharp_em_transitive_subordinal V.omega_ord.1 xo sub).elim
    (fun eq => eq.symm ▸ xu) (tr _ xu _)

theorem sharp_actual_em_inner_limits_omega
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (ji : J i) : V.mem V.omega i := by
  obtain ⟨_,cut,_⟩ := tail.cuts i ji
  exact sharp_actual_em_inner_cut_omega (sharp_actual_em_inner_zf V A) cut

theorem sharp_actual_em_inner_limits_empty
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (ji : J i) : V.mem V.empty i :=
  (tail.ord i ji).1.1 _ (sharp_actual_em_inner_limits_omega tail ji) _ V.laws.infinity.1.1

/-- All grammar slots and the canonical parser rank occur together at
one actual marked limit level obtained from the given tail. -/
theorem sharp_actual_em_inner_parameters {B : V.obj} (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ (v : Nat → V.obj), ∃ P K, V.Product V.omega V.omega P ∧
      sharpEMPaddedCodes V P (v 0) ∧ SharpEMGrammarAt V A v K ∧
      (∀ n, sharpLiteralConstructible V A (v n)) ∧ sharpLiteralConstructible V A K := by
  obtain ⟨a,ja,ga⟩ := sharp_actual_em_receiver_cofinal og tail.blocks γ og
  have oa := (tail.ord a ja).1
  have lim := sharp_actual_em_inner_limits tail ja
  obtain ⟨U,level,_,au,sub,_⟩ := sharp_actual_em_history_level ag oa ga
  have wu := sub _ (sharp_actual_em_inner_limits_omega tail ja)
  obtain ⟨v,P,K,p,stock,G⟩ := sharp_actual_em_padded_grammar V A
  have slots := sharp_actual_em_limit_slots oa lim level wu au p stock G
  obtain ⟨L,grammar,lu⟩ := sharp_actual_em_limit_rank oa lim level wu p stock G
  exact ⟨v,P,L,p,stock,grammar,fun n => ⟨a,U,oa,level,slots n⟩,a,U,oa,level,lu⟩

end IU13B2.Dyadic.InternalTree.Loom
