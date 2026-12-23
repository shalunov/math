module
public import UniformArrayCoreExact
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

def twoRecord {T : Type u} (x y : T) : Fin 2 → T := Fin.cases x (fun _ => y)

@[simp] theorem twoRecord_zero {T : Type u} (x y : T) : twoRecord x y 0 = x := rfl
@[simp] theorem twoRecord_one {T : Type u} (x y : T) : twoRecord x y 1 = y := rfl

theorem twoRecord_eta {T : Type u} (x : Fin 2 → T) : twoRecord (x 0) (x 1) = x := by
  funext i
  fin_cases i <;> rfl

theorem arrayReceives_trans {r : ℕ} {a b c : Cardinal.{u}} {X : Type u}
    {A : Array r a X} {B : Array r b X} {C : Array r c X}
    (h : ArrayReceives A B) (g : ArrayReceives B C) : ArrayReceives A C := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨fun i => m i ∘ l i,fun x => (hm (fun i => l i (x i))).trans (hl x)⟩

def sumSlot {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) : Slot b ⊕ Slot b ↪ Slot b :=
  toOrdinalSlots (by
    simp only [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_ord_toType]
    exact (Cardinal.add_eq_self hb).le)

def mergeArrays {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) {r : ℕ} (k : Fin r) {X : Type u}
    (A B : Array r b X) : Array r b X :=
  letI : Nonempty (Slot b ⊕ Slot b) := ⟨Sum.inl (zeroSlot hb)⟩
  let get := Function.invFun (sumSlot hb)
  fun x => match get (x k) with
    | Sum.inl _ => A (fun i => Sum.elim id id (get (x i)))
    | Sum.inr _ => B (fun i => Sum.elim id id (get (x i)))

theorem mergeArrays_left {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) {r : ℕ} (k : Fin r) {X : Type u}
    (A B : Array r b X) : ArrayReceives A (mergeArrays hb k A B) := by
  let : Nonempty (Slot b ⊕ Slot b) := ⟨Sum.inl (zeroSlot hb)⟩
  refine ⟨fun _ x => sumSlot hb (Sum.inl x),fun x => ?_⟩
  have h (t : Slot b ⊕ Slot b) : Function.invFun (sumSlot hb) (sumSlot hb t) = t :=
    Function.leftInverse_invFun (sumSlot hb).injective t
  simp [mergeArrays,h]

theorem mergeArrays_right {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) {r : ℕ} (k : Fin r) {X : Type u}
    (A B : Array r b X) : ArrayReceives B (mergeArrays hb k A B) := by
  let : Nonempty (Slot b ⊕ Slot b) := ⟨Sum.inl (zeroSlot hb)⟩
  refine ⟨fun _ x => sumSlot hb (Sum.inr x),fun x => ?_⟩
  have h (t : Slot b ⊕ Slot b) : Function.invFun (sumSlot hb) (sumSlot hb t) = t :=
    Function.leftInverse_invFun (sumSlot hb).injective t
  simp [mergeArrays,h]

theorem arrayCover_finite_one {a b q : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hq : q < ℵ₀)
    {r : ℕ} (k : Fin r) {X : Type u} [Nonempty X] : ArrayCover r a b X q → ArrayCover r a b X 1 :=
  cofinalAt_finite_single q hq (fun _ => Classical.choice inferInstance) (mergeArrays hb k)
    (fun _ A B h => arrayReceives_trans h (mergeArrays_left hb k A B))
    (fun _ A B h => arrayReceives_trans h (mergeArrays_right hb k A B))

theorem curry_one_step {n : ℕ} {a b q : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b)
    (h₂ : ArrayCover 2 a b (Slot b) q) (hn : ArrayCover n a b (Slot b) q) :
    ArrayCover (n+1) a b (Slot b) q := by
  classical
  let E := toOrdinalSlots (slot_card_power ha n)
  let : Nonempty (Fin n → Slot a) := ⟨fun _ => zeroSlot ha⟩
  let de := Function.invFun E
  have deE (x : Fin n → Slot a) : de (E x) = x := Function.leftInverse_invFun E.injective x
  let assemble (P : Array 2 b (Slot b) × Array n b (Slot b)) : Array (n+1) b (Slot b) :=
    fun x => P.1 (twoRecord (P.2 (Fin.init x)) (x (Fin.last n)))
  obtain ⟨S,hS,cov₂⟩ := h₂
  obtain ⟨T,hT,covn⟩ := hn
  let Z := Set.range (fun v : S × T => assemble (v.1.val,v.2.val))
  have hZ : Cardinal.mk Z ≤ q*q := by
    apply Cardinal.mk_range_le.trans
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact mul_le_mul' hS hT
  have hCov : ArrayCover (n+1) a b (Slot b) (q*q) := ⟨Z,hZ,fun A => by
    let Q : Array 2 a (Slot b) := fun x => A (Fin.snoc (de (x 0)) (x 1))
    obtain ⟨P,hP,l,hl⟩ := cov₂ Q
    let V : Array n a (Slot b) := fun x => l 0 (E x)
    obtain ⟨R,hR,m,hm⟩ := covn V
    let lab : Fin (n+1) → Slot a → Slot b := @Fin.snoc n (fun _ => Slot a → Slot b) m (l 1)
    refine ⟨assemble (P,R),⟨(⟨P,hP⟩,⟨R,hR⟩),rfl⟩,⟨lab,fun x => ?_⟩⟩
    have hi : Fin.init (fun i => lab i (x i)) = fun i => m i (Fin.init x i) := by
      funext i
      simp only [lab,Fin.init,Fin.snoc_castSucc]
    have hh := hl (twoRecord (E (Fin.init x)) (x (Fin.last n)))
    have hh' : (fun i => l i (twoRecord (E (Fin.init x)) (x (Fin.last n)) i)) =
        twoRecord (l 0 (E (Fin.init x))) (l 1 (x (Fin.last n))) := by
      funext i
      fin_cases i <;> rfl
    rw [hh'] at hh
    change P (twoRecord (R (Fin.init (fun i => lab i (x i)))) (lab (Fin.last n) (x (Fin.last n)))) = _
    have hlast : lab (Fin.last n) = l 1 := by
      change @Fin.snoc n (fun _ => Slot a → Slot b) m (l 1) (Fin.last n) = l 1
      simp
    rw [hi,hlast,hm]
    change P (twoRecord (l 0 (E (Fin.init x))) (l 1 (x (Fin.last n)))) = A x
    rw [hh]
    change A (Fin.snoc (de (E (Fin.init x))) (x (Fin.last n))) = _
    rw [deE,Fin.snoc_init_self]⟩
  by_cases hq : ℵ₀ ≤ q
  · exact array_cover_mono (Cardinal.mul_eq_self hq).le hCov
  · have hk : q*q < ℵ₀ := Cardinal.mul_lt_aleph0 (lt_of_not_ge hq) (lt_of_not_ge hq)
    let k : Fin (n+1) := ⟨0,by omega⟩
    let : Nonempty (Slot b) := slot_nonempty hb
    have hq1 : 1 ≤ q := by
      obtain ⟨P,hP,_⟩ := cov₂ (fun _ => zeroSlot hb)
      exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨P,hP⟩⟩)).trans hS
    exact array_cover_mono hq1 (arrayCover_finite_one hb hk k hCov)

theorem repeat_to_binary {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    {X : Type u} (q : Cardinal.{u}) : ArrayCover r a b X q → ArrayCover 2 a b X q := by
  let i₀ : Fin r := ⟨0,by omega⟩
  let i₁ : Fin r := ⟨1,by omega⟩
  have h01 : i₁ ≠ i₀ := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  let E := toOrdinalSlots (slot_card_power hb r)
  let : Nonempty (Fin r → Slot b) := ⟨fun _ => zeroSlot hb⟩
  let rd := Function.invFun E
  have hr' (x : Fin r → Slot b) : rd (E x) = x := Function.leftInverse_invFun E.injective x
  let ask (A : Array 2 a X) : Array r a X := fun t => A (twoRecord (t i₀) (t i₁))
  let read (H : Array r b X) : Array 2 b X := fun t =>
    H (fun i => if i = i₀ then rd (t 0) i else rd (t 1) i)
  refine cofinalAt_of_coding ask read ?_ q
  rintro A H ⟨f,hf⟩
  refine ⟨fun _ y => E (fun i => f i y),fun x => ?_⟩
  unfold read
  simp only [hr']
  let z (i : Fin r) : Slot a := if i = i₀ then x 0 else x 1
  have hz : (fun i => if i = i₀ then f i (x 0) else f i (x 1)) = fun i => f i (z i) := by
    funext i
    by_cases hi : i = i₀ <;> simp [z,hi]
  rw [hz,hf]
  change A (twoRecord (z i₀) (z i₁)) = A x
  simp only [z,ite_eq_left rfl,ite_eq_right h01,twoRecord_eta]

theorem arity_reduce_largest {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (q : Cardinal.{u}) :
    ArrayCover r a b (Slot b) q ↔ ArrayCover 2 a b (Slot b) q := by
  refine ⟨repeat_to_binary hr hb q,fun h => ?_⟩
  induction r,hr using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact curry_one_step ha hb h ih

#print axioms arity_reduce_largest
end
end IU.Root.Packing
