import IUPrintedCentralDeletionExtension1591
import UniformArrayBitsExact

namespace Blocks
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups
open InvariantsUniversality.Deletion.SupportPacking
open scoped Classical
universe u
variable {n : ℕ} {a b δ : Cardinal.{u}} {X : Type u} [Nonempty X]

theorem common_cover (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hδ : δ ≤ a) (hpow : b ^ δ = b)
    (hx : #X ≤ 2 ^ δ) :
    ∃ S : Set (IU.Root.Packing.Array (n+1) b X), #S ≤ ArrayNumber (n+1) a b Bitslot.{u} ∧
    ∀ D : IU.Root.Packing.Array (n+1) a X, ∃ H ∈ S, ∃ e : Slot a ↪ Slot b,
      ∀ v, H (e ∘ v) = D v := by
  have hb := ha.trans hab
  obtain ⟨c⟩ := cardinal_bits_injection hx
  let code := (toOrdinalSlots (le_refl (#X))).trans c
  have h : ArrayCover (n+1) a b X (ArrayNumber (n+1) a b Bitslot.{u}) :=
    bitPacking_upper 0 ha hb hδ hpow code _ ((arrayCover_iff_number ha hab _).mpr le_rfl)
  obtain ⟨S,hS,hrecv⟩ := h
  let tag : Slot a ↪ Slot b := toOrdinalSlots ((mk_ord_toType a).trans_le hab)
  let t : HostLabels b (n+1) ↪ Slot b := toOrdinalSlots (hostLabels_card hb _)
  let _ : Nonempty (HostLabels b (n+1)) := ⟨(fun _ => zeroSlot hb, zeroSlot hb)⟩
  let read : S → IU.Root.Packing.Array (n+1) b X :=
    fun H v => H.val (fun i => (Function.invFun t (v i)).1 i)
  refine ⟨Set.range read,mk_range_le.trans hS,?_⟩
  intro D
  obtain ⟨H,hH,f,hf⟩ := hrecv D
  let e : Slot a ↪ HostLabels b (n+1) :=
    ⟨fun x => (fun i => f i x,tag x),fun _ _ h => tag.injective (congrArg Prod.snd h)⟩
  refine ⟨_,⟨⟨H,hH⟩,rfl⟩,e.trans t,fun v => ?_⟩
  change H (fun i => (Function.invFun t (t (e (v i)))).1 i) = _
  simp only [Function.leftInverse_invFun t.injective _]
  exact hf v

end Blocks
