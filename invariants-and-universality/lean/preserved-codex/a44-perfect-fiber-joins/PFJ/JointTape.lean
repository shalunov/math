import PFJ.Pack
import Martin.Measure.Interleave

/-!
# Pooling addresses and the extracted tape

The address columns are moved along one fixed bijection of bit positions.
The resulting tape is interleaved with the independent tape from edge packing.
All maps and the inverse are continuous, and the law is the original fair coin
even when the mask varies with the addresses being encoded.
-/

open MeasureTheory Martin.Computability

namespace PFJ.Pack
noncomputable section

variable {I : Type} [Fintype I] [Nonempty I]

def addressIndex (I : Type) [Fintype I] [Nonempty I] : ℕ ≃ I × ℕ :=
  nonempty_equiv_of_countable.some

def pool (z : I → Tape) (n : ℕ) : Bool :=
  z (addressIndex I n).1 (addressIndex I n).2

def unpool (r : Tape) (i : I) (n : ℕ) : Bool :=
  r ((addressIndex I).symm (i, n))

@[simp] theorem unpool_pool (z : I → Tape) : unpool (pool z) = z := by
  funext i n
  simp [unpool, pool]

@[simp] theorem pool_unpool (r : Tape) : pool (unpool (I := I) r) = r := by
  funext n
  simp [pool, unpool]

@[fun_prop] theorem continuous_pool : Continuous (pool (I := I)) :=
  continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply _)

@[fun_prop] theorem continuous_unpool : Continuous (unpool (I := I)) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _

theorem pool_law :
    MeasurePreserving (pool (I := I)) (Measure.pi fun _ : I ↦ Martin.fairCoin) Martin.fairCoin := by
  classical
  let c := MeasurableEquiv.curry I ℕ Bool
  have hc : MeasurePreserving c.symm (Measure.pi fun _ : I ↦ Martin.fairCoin)
      (Martin.coinMeasure (I × ℕ)) := by
    rw [← Measure.infinitePi_eq_pi]
    exact ⟨c.symm.measurable, Measure.infinitePi_map_curry_symm (fun _ _ ↦ Martin.fairBit)⟩
  exact (PFJ.Cyclic.coin_embedding (addressIndex I).toEmbedding).comp hc

def blend (z : I → Tape) (r : Tape) : Tape := join (pool z) r

def unblend (x : Tape) : (I → Tape) × Tape :=
  (unpool (fun n ↦ x (2*n)), fun n ↦ x (2*n+1))

@[fun_prop] theorem continuous_blend : Continuous (Function.uncurry (blend (I := I))) :=
  continuous_join.comp ((continuous_pool.comp continuous_fst).prodMk continuous_snd)

@[fun_prop] theorem continuous_unblend : Continuous (unblend (I := I)) :=
  (continuous_unpool.comp (continuous_pi fun n ↦ continuous_apply (2*n))).prodMk
    (continuous_pi fun n ↦ continuous_apply (2*n+1))

@[simp] theorem unblend_blend (z : I → Tape) (r : Tape) :
    unblend (blend z r) = (z, r) := by
  simp [unblend, blend]

@[simp] theorem blend_unblend (x : Tape) :
    blend (unblend (I := I) x).1 (unblend (I := I) x).2 = x := by
  simp only [unblend, blend, pool_unpool]
  funext n
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h | h
  · rw [h, join_even]
  · rw [h, join_odd]

theorem blend_law :
    MeasurePreserving (Function.uncurry (blend (I := I)))
      ((Measure.pi fun _ : I ↦ Martin.fairCoin).prod Martin.fairCoin) Martin.fairCoin :=
  Martin.fairCoin_join.comp (pool_law.prod (MeasurePreserving.id _))

theorem unblend_law :
    MeasurePreserving (unblend (I := I)) Martin.fairCoin
      ((Measure.pi fun _ : I ↦ Martin.fairCoin).prod Martin.fairCoin) := by
  have h := blend_law (I := I)
  have hu := (continuous_unblend (I := I)).measurable
  refine ⟨hu, ?_⟩
  conv_lhs => rw [← h.map_eq, Measure.map_map hu h.measurable]
  have he : unblend ∘ Function.uncurry (blend (I := I)) = id :=
    funext fun x ↦ unblend_blend x.1 x.2
  rw [he, Measure.map_id]

variable {k : ℕ} [NeZero k]

/-- All addresses retain their original randomness when the observed edge
field is incorporated. -/
theorem joint_law (β : Tape) {M : (I → Tape) → Mask k}
    (hm : Measurable M) (ha : ∀ z, Active (M z)) :
    MeasurePreserving (fun q : Sample k β × (I → Tape) ↦
      blend q.2 (encode (M q.2) (observe (M q.2) q.1)))
      ((law k β).prod (Measure.pi fun _ : I ↦ Martin.fairCoin)) Martin.fairCoin :=
  (blend_law (I := I)).comp
    ((encode_prod_law _ β hm (Filter.Eventually.of_forall ha)).comp Measure.measurePreserving_swap)

variable {J : Type} [Fintype J]

theorem restrict_law (S : Finset J) :
    MeasurePreserving (fun z : J → Tape ↦ S.restrict z)
      (Measure.pi fun _ : J ↦ Martin.fairCoin) (Measure.pi fun _ : S ↦ Martin.fairCoin) := by
  classical
  rw [← Measure.infinitePi_eq_pi (fun _ : J ↦ Martin.fairCoin)]
  exact ⟨measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply i.val),
    Measure.infinitePi_map_restrict _⟩

/-- Only addresses indexed by the chosen face occur in the resulting tape.
Unused addresses and all unobserved shares have been integrated out. -/
theorem joint_law_restrict (S : Finset J) [Nonempty S]
    (β : Tape) {M : (S → Tape) → Mask k} (hm : Measurable M) (ha : ∀ z, Active (M z)) :
    MeasurePreserving (fun q : Sample k β × (J → Tape) ↦
      blend (S.restrict q.2) (encode (M (S.restrict q.2)) (observe (M (S.restrict q.2)) q.1)))
      ((law k β).prod (Measure.pi fun _ : J ↦ Martin.fairCoin)) Martin.fairCoin :=
  (joint_law β hm ha).comp ((MeasurePreserving.id _).prod (restrict_law S))

end
end PFJ.Pack
