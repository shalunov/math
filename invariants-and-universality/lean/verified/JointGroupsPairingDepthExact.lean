module
public import JointGroupsPairingExact

@[expose] public section
open scoped commutatorElement
universe u v w
namespace IU.Root.Ch17.JointGroups.PairingGroup
variable {A : Type u} {B : Type v} {D : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
variable {t : A →+ B →+ D}

def row (t : A →+ B →+ D) : Multiplicative A →* PairingGroup t where
  toFun a := ⟨a.toAdd,0,0⟩
  map_one' := rfl
  map_mul' x y := by
    apply extensionality
    · rfl
    · exact (zero_add (0 : B)).symm
    · change 0 = 0 + 0 + t x.toAdd 0
      simp

def col (t : A →+ B →+ D) : Multiplicative B →* PairingGroup t where
  toFun b := ⟨0,b.toAdd,0⟩
  map_one' := rfl
  map_mul' x y := by
    apply extensionality
    · exact (zero_add (0 : A)).symm
    · rfl
    · change 0 = 0 + 0 + t 0 y.toAdd
      simp

theorem row_injective : Function.Injective (row t) :=
  fun _ _ h => congrArg Multiplicative.ofAdd (congrArg left h)

theorem col_injective : Function.Injective (col t) :=
  fun _ _ h => congrArg Multiplicative.ofAdd (congrArg right h)

theorem row_col_commutator (a : A) (b : B) :
    ⁅row t (Multiplicative.ofAdd a), col t (Multiplicative.ofAdd b)⁆ =
      centerEmbedding t (Multiplicative.ofAdd (t a b)) := by
  rw [commutator_coordinates]
  change (⟨0,0,t a b - t 0 0⟩ : PairingGroup t) = ⟨0,0,t a b⟩
  simp

theorem pairing_depth_witness {r a : A} {s v z w : B} {n j : ℕ}
    (hr : n • r = a) (hs : n • s = v) (hz : n • z = w)
    (ho : orderOf (Multiplicative.ofAdd (t r v)) = n) (hj : t r w = j • t r v) :
    RatioAt n j (row t (Multiplicative.ofAdd a)) (col t (Multiplicative.ofAdd v))
      (col t (Multiplicative.ofAdd w)) := by
  refine ⟨row t (Multiplicative.ofAdd r),col t (Multiplicative.ofAdd s),col t (Multiplicative.ofAdd z),
    ?_,?_,?_,?_,?_⟩
  · rw [← map_pow]
    exact congrArg (fun x => row t (Multiplicative.ofAdd x)) hr
  · rw [← map_pow]
    exact congrArg (fun x => col t (Multiplicative.ofAdd x)) hs
  · rw [← map_pow]
    exact congrArg (fun x => col t (Multiplicative.ofAdd x)) hz
  · rwa [row_col_commutator,orderOf_injective _ centerEmbedding_injective]
  · rw [row_col_commutator,row_col_commutator,← map_pow]
    exact congrArg (fun x => centerEmbedding t (Multiplicative.ofAdd x)) hj

#print axioms pairing_depth_witness
end IU.Root.Ch17.JointGroups.PairingGroup
