import IU13BNativeMSIndexedOrdinalFields
import RelayReachabilityGlobalNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

/-- One old ordinal genuinely covers both entire actual ordinal
ranges, including zero even if both index domains are empty. No
assumption about an external supremum or a regular cardinal is used. -/
theorem native_two_actual_ordinal_banks_bound {I I' A A' D D' : M.obj}
    (am : M.Map A I D) (a'm : M.Map A' I' D')
    (o : ∀ i, M.mem i I → M.Ordinal (M.app A i))
    (o' : ∀ i, M.mem i I' → M.Ordinal (M.app A' i)) :
    ∃ Ω, M.Ordinal Ω ∧ M.mem M.empty Ω ∧
      (∀ i, M.mem i I → M.sub (M.app A i) Ω) ∧
      (∀ i, M.mem i I' → M.sub (M.app A' i) Ω) := by
  let C := M.sUnion (M.pair (M.sUnion (M.pair D D')) (M.singleton M.omega))
  obtain ⟨R,r⟩ := M.cut C (push A (push A' (M.env M.omega)))
    (fun t => (∃ i, M.atPair (t 1) i (t 0)) ∨ (∃ j, M.atPair (t 2) j (t 0)) ∨ t 0 = t 3)
    (by sets16410)
  change ∀ x, M.mem x R ↔ M.mem x C ∧
    ((∃ i, M.atPair A i x) ∨ (∃ j, M.atPair A' j x) ∨ x = M.omega) at r
  have sub₀ : M.sub D C := fun x hx => (M.laws.union_spec _ _).mpr
    ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),(M.laws.union_spec _ _).mpr
      ⟨D,(M.laws.pair_spec _ _ _).mpr (.inl rfl),hx⟩⟩
  have sub₁ : M.sub D' C := fun x hx => (M.laws.union_spec _ _).mpr
    ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),(M.laws.union_spec _ _).mpr
      ⟨D',(M.laws.pair_spec _ _ _).mpr (.inr rfl),hx⟩⟩
  have wC : M.mem M.omega C := (M.laws.union_spec _ _).mpr
    ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  have wR := (r _).mpr ⟨wC,.inr (.inr rfl)⟩
  have oro x (xr : M.mem x R) : M.Ordinal x := by
    rcases ((r _).mp xr).2 with ⟨i,h⟩|⟨j,h⟩|rfl
    · exact (map_at am h) ▸ o _ (pair_domain am h).1
    · exact (map_at a'm h) ▸ o' _ (pair_domain a'm h).1
    · exact M.omega_ord
  refine ⟨M.sUnion R,union_ordinals_native oro,
    (M.laws.union_spec _ _).mpr ⟨_,wR,M.laws.infinity.1.1⟩,?_ ,?_⟩
  · intro i ii x hx
    obtain ⟨aD,ai⟩ := am.2 _ ii
    exact (M.laws.union_spec _ _).mpr ⟨_,(r _).mpr ⟨sub₀ _ aD,.inl ⟨i,ai⟩⟩,hx⟩
  · intro i ii x hx
    obtain ⟨aD,ai⟩ := a'm.2 _ ii
    exact (M.laws.union_spec _ _).mpr ⟨_,(r _).mpr ⟨sub₁ _ aD,.inr (.inl ⟨i,ai⟩)⟩,hx⟩

/-- Obtain the shared actual label alphabet directly from the two
packed ordinal banks, with exact literal height readback. -/
theorem native_common_packed_ordinal_height
    {α I I' Y Y' N N' H H' W W' : M.obj}
    (hm : M.Map H I W) (hm' : M.Map H' I' W')
    (p : ∀ s, M.mem s I →
      NativeOrdinalPowerPack M (M.app Y s) (M.app N s) α (M.app H s))
    (p' : ∀ s, M.mem s I' →
      NativeOrdinalPowerPack M (M.app Y' s) (M.app N' s) α (M.app H' s)) :
    ∃ Ω, M.Ordinal Ω ∧ M.mem M.empty Ω ∧
      (∀ s h, M.mem s I → OrdPackFieldRead M .orderType (M.app H s) h → M.sub h Ω) ∧
      (∀ s h, M.mem s I' → OrdPackFieldRead M .orderType (M.app H' s) h → M.sub h Ω) := by
  have shape {I Y N H : M.obj} (p : ∀ s, M.mem s I →
      NativeOrdinalPowerPack M (M.app Y s) (M.app N s) α (M.app H s))
      (s : M.obj) (ss : M.mem s I) : ∃ F T L q, q = M.ordered T L ∧ M.app H s = M.ordered F q := by
    obtain ⟨F,T,L,q,eq,h,_⟩ := p _ ss
    exact ⟨F,T,L,q,eq,h⟩
  have ordRead {I Y N H : M.obj} (p : ∀ s, M.mem s I →
      NativeOrdinalPowerPack M (M.app Y s) (M.app N s) α (M.app H s))
      (s h : M.obj) (ss : M.mem s I)
      (he : OrdPackFieldRead M .orderType (M.app H s) h) : M.Ordinal h := by
    obtain ⟨F,T,L,q,eq,x,r⟩ := p _ ss
    have tR : OrdPackFieldRead M .orderType (M.app H s) T := ⟨F,T,L,q,eq,x,rfl⟩
    exact (ord_pack_field_unique tR he) ▸ r.2.1
  obtain ⟨D,A,am,a⟩ := actual_ordinal_pack_field .orderType hm (shape p)
  obtain ⟨D',A',a'm,a'⟩ := actual_ordinal_pack_field .orderType hm' (shape p')
  obtain ⟨Ω,ord,zero,low,high⟩ := native_two_actual_ordinal_banks_bound am a'm
    (fun s ss => ordRead p _ _ ss (a _ ss)) (fun s ss => ordRead p' _ _ ss (a' _ ss))
  exact ⟨Ω,ord,zero,
    fun s h ss r => (ord_pack_field_unique (a _ ss) r) ▸ low _ ss,
    fun s h ss r => (ord_pack_field_unique (a' _ ss) r) ▸ high _ ss⟩

end IU13B1.NativeProjection
