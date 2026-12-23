module
public import UniformArrayCoreExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

def bitAxisTag {a δ : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hδ : δ ≤ a) : Slot a × Slot δ ↪ Slot a :=
  toOrdinalSlots (slot_card_pair ha (Cardinal.mk_ord_toType a).le ((Cardinal.mk_ord_toType δ).trans_le hδ))

def requestBits {r : ℕ} {a δ : Cardinal.{u}} {X : Type u}
    (k : Fin r) (e : Slot a × Slot δ ↪ Slot a) (code : X → Slot δ → Bitslot.{u})
    (A : Array r a X) : Array r a Bitslot.{u} :=
  fun x => if h : ∃ y, e y = x k then code (A (Function.update x k h.choose.1)) h.choose.2 else ⟨false⟩

theorem requestBits_test {r : ℕ} {a δ : Cardinal.{u}} {X : Type u}
    (k : Fin r) (e : Slot a × Slot δ ↪ Slot a) (code : X → Slot δ → Bitslot.{u})
    (A : Array r a X) (x : Fin r → Slot a) (d : Slot δ) :
    requestBits k e code A (Function.update x k (e (x k,d))) = code (A x) d := by
  have h : ∃ y, e y = (Function.update x k (e (x k,d))) k := ⟨(x k,d),by simp⟩
  have hname : h.choose = (x k,d) := e.injective (h.choose_spec.trans (Function.update_self _ _ _))
  unfold requestBits
  rw [dite_eq_left h,hname]
  have hv : Function.update (Function.update x k (e (x k,d))) k (x k) = x := by
    ext j
    by_cases hj : j = k
    · subst j; simp
    · simp [Function.update_of_ne hj]
  rw [hv]

theorem bitPacking_upper {r : ℕ} (k : Fin r) {a b δ : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (hδ : δ ≤ a) (hpow : b ^ δ = b)
    {X : Type u} [Nonempty X] (code : X ↪ (Slot δ → Bitslot.{u})) (q : Cardinal.{u}) :
    ArrayCover r a b Bitslot.{u} q → ArrayCover r a b X q := by
  let E := bitAxisTag ha hδ
  have hfn : Cardinal.mk (Slot δ → Slot b) ≤ b := by
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType,Cardinal.mk_ord_toType,hpow]
  let B : (Slot b × (Slot δ → Slot b)) ↪ Slot b :=
    toOrdinalSlots (slot_card_pair hb (Cardinal.mk_ord_toType b).le hfn)
  let : Nonempty (Slot b × (Slot δ → Slot b)) := ⟨zeroSlot hb,fun _ => zeroSlot hb⟩
  let un := Function.invFun B
  have hu (v : Slot b × (Slot δ → Slot b)) : un (B v) = v := Function.leftInverse_invFun B.injective v
  let rd := Function.invFun code
  have hr := Function.leftInverse_invFun code.injective
  let receive (H : Array r b Bitslot.{u}) : Array r b X :=
    fun x => rd (fun d => H (Function.update (fun i => (un (x i)).1) k ((un (x k)).2 d)))
  refine cofinalAt_of_coding (requestBits k E code) receive ?_ q
  rintro A H ⟨l,hl⟩
  refine ⟨fun i x => B (l i x,fun d => l i (E (x,d))),fun x => ?_⟩
  change rd (fun d => H (Function.update
    (fun i => (un (B (l i (x i),fun d => l i (E (x i,d))))).1) k
    ((un (B (l k (x k),fun d => l k (E (x k,d))))).2 d))) = A x
  have hw : (fun d => H (Function.update (fun i => l i (x i)) k (l k (E (x k,d))))) = code (A x) := by
    funext d
    have hupdate : Function.update (fun i => l i (x i)) k (l k (E (x k,d))) =
        (fun i => l i ((Function.update x k (E (x k,d))) i)) := by
      funext i
      by_cases h : i = k
      · subst i; simp
      · simp [Function.update_of_ne h]
    rw [hupdate,hl,requestBits_test]
  simp only [hu]
  rw [hw]
  exact hr _

theorem cardinal_bits_injection {δ d : Cardinal.{u}} (h : d ≤ 2 ^ δ) :
    Nonempty (Slot d ↪ (Slot δ → Bitslot.{u})) := by
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_ord_toType,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  have hb : Cardinal.mk (Bitslot.{u}) = 2 := by simp
  rwa [hb]

theorem color_pack_bits {r : ℕ} (hr : 2 ≤ r) {a b δ d : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (hδ : δ ≤ a) (hpow : b ^ δ = b)
    (h2 : 2 ≤ d) (hd : d ≤ 2 ^ δ) (q : Cardinal.{u}) :
    ArrayCover r a b (Slot d) q ↔ ArrayCover r a b Bitslot.{u} q := by
  let k : Fin r := ⟨0,by omega⟩
  have hN : Nonempty (Slot d) := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_ord_toType]
    exact (show (0 : Cardinal.{u}) < 2 by simp).trans_le h2 |>.ne')
  let e := Classical.choice (cardinal_bits_injection hd)
  exact ⟨array_bit_lower (by rwa [Cardinal.mk_ord_toType]) q,bitPacking_upper k ha hb hδ hpow e q⟩

#print axioms color_pack_bits
end
end IU.Root.Packing
