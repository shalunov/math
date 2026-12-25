import PID.Word
import PID.Stages
import PID.SmithStages
import PID.Binary

/-! Stage generator labels, element names, and the distinguished alphabet.
A stage generator is labelled by its stage and its value in the original
module. Including unused labels keeps the carrier uniform. -/
namespace PIDVariant
noncomputable section
open scoped Cardinal Classical
universe u
variable {R A Y : Type u} [CommRing R] [AddCommGroup A] [Module R A]

abbrev Letter (R A : Type u) := (ℕ × A) ⊕ A ⊕ Alphabet R
def token (R A : Type u) (a : Alphabet R) : Letter R A := .inr (.inr a)
def tagVal : Letter R A → A
  | .inl (_,x) => x
  | .inr (.inl x) => x
  | .inr (.inr _) => 0

omit [CommRing R] [AddCommGroup A] [Module R A] in
theorem letter_size [Countable R] {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (h : #A ≤ a) :
    #(Letter R A) ≤ a := by
  have ht : #(Alphabet R) ≤ a := Cardinal.mk_le_aleph0.trans ha
  simp only [Letter,Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,
    Cardinal.lift_uzero,Cardinal.lift_id]
  exact (add_le_add ((mul_le_mul' ha h).trans_eq (Cardinal.mul_eq_self ha))
    ((add_le_add h ht).trans_eq (Cardinal.add_eq_self ha))).trans_eq (Cardinal.add_eq_self ha)

abbrev Big (R Y : Type u) [CommRing R] := Reduced R (Bank R Y)
def interpret (m : Alphabet R → Y) (u : ℕ → Tape Y) : Big R Y :=
  sequenceMk R (Bank R Y) fun n => read m (u n)

namespace Stages
variable (T : Stages R A) (e : Letter R A ↪ Y)

def toGuest (n : ℕ) : CSum (T.d n) →ₗ[R] A :=
  (T.S n).subtype.comp (T.eqv n).symm.toLinearMap

def tag (n : ℕ) (i : T.I n) : Letter R A := .inl (n,T.toGuest n (gen (T.d n) i))

theorem tag_injective (n : ℕ) : Function.Injective (T.tag n) := by
  intro i j h
  exact gen_inj _ (T.proper n) ((T.eqv n).symm.injective
    (Subtype.ext (congrArg Prod.snd (Sum.inl.inj h))))

def bankMap (n : ℕ) : T.S n →ₗ[R] Bank R Y :=
  (includeSum (T.d n) (e ∘ T.tag n)).comp (T.eqv n).toLinearMap

def embed : A →ₗ[R] Big R Y := stageEmbedding T.S T.mono T.covers (T.bankMap e)

theorem embed_pure [IsDomain R] [IsPrincipalIdealRing R] :
    PureLinearEmbedding (T.embed e) := by
  choose p hp using fun n => include_split (T.d n) (e ∘ T.tag n)
    (e.injective.comp (T.tag_injective n))
  apply stageEmbedding_pure T.S T.mono T.covers (T.bankMap e)
    (fun n => (T.eqv n).symm.toLinearMap.comp (p n))
  intro n x
  exact (congrArg (T.eqv n).symm (hp n ((T.eqv n) x))).trans ((T.eqv n).symm_apply_apply x)

def message (x : A) (n : ℕ) : Tape (Letter R A) :=
  let l := if h : x ∈ T.S n then (expand (T.d n) (T.eqv n ⟨x,h⟩)).choose else []
  write (token R A) (liftLetters (T.d n) (T.tag n) l)

theorem interpret_message (x : A) :
    interpret (e ∘ token R A) (fun n j k => e (T.message x n j k)) = T.embed e x := by
  have hm : Function.Injective (e ∘ token R A) :=
    e.injective.comp (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
  apply (sequenceMk_eq_iff R _ (stageThread T.S (T.bankMap e) x)).mpr
  obtain ⟨N,hN⟩ := stage_eventual T.S T.mono T.covers x
  refine ⟨N, fun n hn => ?_⟩
  let l := (expand (T.d n) (T.eqv n ⟨x,hN n hn⟩)).choose
  have hw : (fun j k => e (T.message x n j k)) =
      write (e ∘ token R A) (liftLetters (T.d n) (e ∘ T.tag n) l) := by
    funext j k
    simp only [message,dite_eq_left (hN n hn)]
    exact write_map _ _ _ _ _ _ _
  change read (e ∘ token R A) (fun j k => e (T.message x n j k)) = _
  rw [hw,read_write _ hm,eval_lift,stageThread_in _ _ _ _ (hN n hn)]
  rw [show evalList (T.d n) l = T.eqv n ⟨x,hN n hn⟩ from (expand _ _).choose_spec]
  rfl

end Stages
#print axioms Stages.embed_pure
#print axioms Stages.interpret_message
end
end PIDVariant
