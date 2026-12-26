import ProductAbstract1634
import NegativeTables1634

/-! Reading the Cohen name for a real from observations of the graph
prior to adding reals. Each bound has its own alphabet of old reals.
Only the transmitted index is old. The output itself may be a new
real in the product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order Set EastonGround IU1631 IU1632
universe u
local notation "V" => C K2
variable {B : Type u} [CompleteBooleanAlgebra B] {P : Type u} [Preorder P]

abbrev Alphabet := ∀ k : C K2.{u}, Iic k ↪ Set (ULift.{u} ℕ)

theorem alphabet (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1) : Nonempty Alphabet.{u} := by
  have he (k : C K2.{u}) : #(Iic k) ≤ #(Set (ULift.{u} ℕ)) := by
    rw [mk_set,mk_uLift,mk_nat,lift_aleph0,hCH]
    exact smallSlice inf1 k
  exact ⟨fun k => Classical.choice ((Cardinal.le_def _ _).mp (he k))⟩

def signal (B : Type u) [CompleteBooleanAlgebra B] (e : Alphabet.{u})
    (k a : V) : RealName B := by
  classical
  exact fun n => if h : a ≤ k then if ⟨n⟩ ∈ e k ⟨a,h⟩ then ⊤ else ⊥ else ⊥

theorem signal_apart (B : Type u) [CompleteBooleanAlgebra B] (e : Alphabet.{u})
    (k : V) (a b : Iic k) (h : a ≠ b) :
    equal (signal B e k a.val) (signal B e k b.val) = ⊥ := by
  obtain ⟨⟨n⟩,hn⟩ := not_forall.mp (Set.ext_iff.not.mp ((e k).injective.ne h))
  refine bot_unique ((iInf_le _ n).trans ?_)
  have ha : a.val ≤ k := a.property
  have hb : b.val ≤ k := b.property
  by_cases hl : ⟨n⟩ ∈ e k a
  · have hr : ⟨n⟩ ∉ e k b := fun x => hn (iff_of_true hl x)
    simp [same,signal,ha,hb,hl,hr]
  · have hr : ⟨n⟩ ∈ e k b := Classical.byContradiction fun x => hn (iff_of_false hl x)
    simp [same,signal,ha,hb,hl,hr]

def readSignal (e : Alphabet.{u}) (k : V) (z : RealName (PosetRO P))
    (v : V → RealName (Both P K2)) : RealName (Both P K2) :=
  fun n => ⨆ a : Iic k, leftLift (Add K2) (equal z (signal _ e k a.val)) ⊓ v a.val n

theorem readSignal_at (e : Alphabet.{u}) (k : V) (z : RealName (PosetRO P))
    (v : V → RealName (Both P K2)) (a : V) (ha : a ≤ k) :
    leftLift (Add K2) (equal z (signal _ e k a)) ≤ equal (readSignal e k z v) (v a) := by
  refine le_iInf fun n => le_inf (le_himp_iff.mpr ?_)
    (le_himp_iff.mpr (le_iSup_of_le (⟨a,ha⟩ : Iic k) le_rfl))
  unfold readSignal
  rw [inf_iSup_eq]
  refine iSup_le fun b => ?_
  rcases eq_or_ne (⟨a,ha⟩ : Iic k) b with rfl | hn
  · exact inf_le_right.trans inf_le_right
  · have h : equal z (signal _ e k a) ⊓ equal z (signal _ e k b.val) ≤
        equal (signal (PosetRO P) e k a) (signal _ e k b.val) :=
      eq_trans (eq_rev inf_le_left) inf_le_right
    rw [signal_apart _ e k ⟨a,ha⟩ b hn] at h
    exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      ((leftLift_mono (Add K2) h).trans bot_le)

/-- Bit request for a target whose Cohen name has index A. Both
endpoint labels carry a bound. The larger of those bounds suffices. -/
def request (e : Alphabet.{u}) (b c A : Index B (C K2.{u})) : RealName B :=
  blend b (fun k => blend c (fun l => blend A (fun a => signal B e (max k l) a)))

theorem request_at (e : Alphabet.{u}) (b c A : Index B (C K2.{u})) {p : B}
    {k l a : V} (hb : p ≤ b.piece k) (hc : p ≤ c.piece l) (ha : p ≤ A.piece a) :
    p ≤ equal (request e b c A) (signal B e (max k l) a) :=
  eq_trans (hb.trans (blend_at b _ _)) (eq_trans (hc.trans (blend_at c _ _))
    (ha.trans (blend_at A _ _)))

theorem readObservation (e : Alphabet.{u}) (v : V → RealName (Both P K2))
    (H : V → V → PosetRO P) (b c A : Index (PosetRO P) (C K2.{u}))
    (f : ℕ → Index (PosetRO P) (C K2.{u})) (g : Index (PosetRO P) (C K2.{u}))
    (x : ℕ → V) (y k l a : V) (ha : a ≤ max k l) (p : PosetRO P)
    (hb : p ≤ b.piece k) (hc : p ≤ c.piece l) (hA : p ≤ A.piece a)
    (hx : ∀ n, p ≤ (f n).piece (x n)) (hy : p ≤ g.piece y)
    (h : p ≤ equal (fun n => cell H (f n) g) (request e b c A)) :
    leftLift (Add K2) p ≤ equal (readSignal e (max k l) (fun n => H (x n) y) v) (v a) := by
  refine (leftLift_mono (Add K2) ?_).trans (readSignal_at e _ _ _ _ ha)
  refine eq_trans (eq_rev ?_) (eq_trans h (request_at e b c A hb hc hA))
  exact le_iInf fun n => (le_inf (hx n) hy).trans (fixed_cell H (f n) g (x n) y)

end IU1634.Borel
end
#print axioms IU1634.Borel.readSignal_at
#print axioms IU1634.Borel.readObservation
