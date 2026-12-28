import StageEquality1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M) {P Q R S : InternalForcing M}
  {G : Set R.Conditions} (h : IsProduct P Q R) (k : IsProduct Q P S) (g : Generic R G)

include B W g in
theorem transpose_inclusion :
    extension R G ⊆ extension S (Transposed h k G) := by
  obtain ⟨T,m,d⟩ := filter_in_extension B g
  have a : T ⊆ R.carrier := by
    intro x i
    obtain ⟨p,_,rfl⟩ := (d x).mp i
    exact p.property
  have j := transpose_generic B h k g
  exact extension_minimal (ordinary_zfc B W j) (stock_in_extension S j B.axioms.basic)
    (transpose_subsets B h k g R.carrier_mem m a) d

include B W g in
theorem transpose_model :
    extension S (Transposed h k G) = extension R G := by
  have e : Transposed k h (Transposed h k G) = G := by
    ext r
    obtain ⟨p,q,rfl⟩ := h.unpack r
    exact (transpose_pair k h p q).trans (transpose_pair h k q p)
  have z := transpose_inclusion B W k h (transpose_generic B h k g)
  rw [e] at z
  exact ZFSet.ext fun _ => ⟨fun a => z a,fun a => transpose_inclusion B W h k g a⟩

variable {a b c t : ZFSet.{u}} (v : Levels M l a b c t) {D : Plain M a b c}
  {J : Set D.full.Conditions}

def CohenAfter (B : Ground M l) (P Q : InternalForcing M) (I : Set P.Conditions)
    (K : Set Q.Conditions) (b N : ZFSet.{u}) :=
  ∃ j : Generic P I, IsCohenEnding (K := b) (extension P I) (secondOrder B j Q) K N

include W v in
theorem plain_iteration (j : Generic D.full J) :
    CohenAfter B D.locked D.add (D.last.right J) (D.last.left J) b (extension D.full J) := by
  obtain ⟨S,k⟩ := product_exists D.locked D.add B.space
  have u := transpose_generic B D.last k j
  have r : CohenAfter B D.locked D.add (k.left (Transposed D.last k J))
      (k.right (Transposed D.last k J)) b (extension S (Transposed D.last k J)) :=
    ⟨_,k.cohen_ending B W u (v.steps B).2.1 D.reals⟩
  rwa [transpose_left,transpose_right,transpose_model B W D.last k j] at r

end IU1634.Internal
