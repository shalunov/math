import CertifiedEnding1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R S T : InternalForcing M}

theorem countable_generic [Countable ↥M] (p : P.Conditions) :
    ∃ G, Generic P G ∧ p ∈ G := by
  let : Nonempty ↥M := ⟨⟨_,P.carrier_mem⟩⟩
  obtain ⟨f,s⟩ := exists_surjective_nat ↥M
  have step (n : ℕ) (q : P.Conditions) :
      ∃ r : P.Conditions, P.le r q ∧ ((∃ t : P.Conditions, P.le t q ∧ t.val ∈ (f n).val) →
        r.val ∈ (f n).val) := by
    by_cases h : ∃ t : P.Conditions, P.le t q ∧ t.val ∈ (f n).val
    · obtain ⟨t,l,i⟩ := h
      exact ⟨t,l,fun _ => i⟩
    exact ⟨q,P.refl _,fun e => (h e).elim⟩
  choose next hn using step
  let x : ℕ → P.Conditions := Nat.rec p next
  have le {i j : ℕ} (h : i ≤ j) : P.le (x j) (x i) := by
    induction j, h using Nat.le_induction with
    | base => exact P.refl _
    | succ n _ ih => exact order_mid P (hn n (x n)).1 ih
  let G := {q | ∃ i, P.le (x i) q}
  have m (i) : x i ∈ G := ⟨_,P.refl (x i)⟩
  refine ⟨G,⟨⟨_,m 0⟩,?_,?_,?_⟩,m 0⟩
  · rintro _ _ ⟨i,k⟩ ⟨j,l⟩
    exact ⟨_,m (max i j),order_mid P (le (le_max_left i j)) k,
      order_mid P (le (le_max_right i j)) l⟩
  · rintro _ _ ⟨i,k⟩ l
    exact ⟨i,order_mid P k l⟩
  intro D dm _ h
  obtain ⟨n,a⟩ := s ⟨_,dm⟩
  have eq : (f n).val = D := congrArg Subtype.val a
  exact ⟨_,m (n+1),eq ▸ (hn n (x n)).2 (by rw [eq]; exact h (x n))⟩

def Coupled (h : IsProduct P Q R) (I : Set P.Conditions) (J : Set Q.Conditions) :=
  {r | ∃ p ∈ I, ∃ q ∈ J, r = h.pack p q}

theorem coupled_parts (h : IsProduct P Q R) {I : Set P.Conditions} {J : Set Q.Conditions}
    (i : Generic P I) (j : Generic Q J) :
    h.left (Coupled h I J) = I ∧ h.right (Coupled h I J) = J := by
  constructor
  · ext x
    constructor
    · rintro ⟨y,p,m,q,_,e⟩
      have k : x = p := Subtype.ext (pair_inj.mp (congrArg Subtype.val e)).1
      exact k.symm ▸ m
    obtain ⟨y,l⟩ := j.nonempty
    exact fun a => ⟨_,x,a,y,l,rfl⟩
  ext x
  constructor
  · rintro ⟨y,p,_,q,m,e⟩
    have k : x = q := Subtype.ext (pair_inj.mp (congrArg Subtype.val e)).2
    exact k.symm ▸ m
  obtain ⟨y,l⟩ := i.nonempty
  exact fun a => ⟨_,y,l,x,a,rfl⟩

end IU1634.Internal
