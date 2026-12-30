import SharpActualEMRangeRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}
variable {k v Y d n R O C E S Z B F T a : V.obj}


theorem sharp_actual_em_range_trim (nw : V.mem n V.omega) (am : V.Map a V.omega U)
    (ak : V.mem A K) (head : ∀ h, V.mem h n → V.mem (V.app a h) K) :
    ∃ b, V.Map b V.omega K ∧ ∀ h, V.mem h n → V.app a h = V.app b h := by
  obtain ⟨r,h⟩ := V.relate V.omega K (push n (push a (V.env A)))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega K r (fun i x => (V.mem i n → V.atPair a i x) ∧
    (¬ V.mem i n → x = A)) at h
  obtain ⟨b,bm,read⟩ := select h (fun i iw => by
    by_cases e : V.mem i n
    · exact ⟨_,head _ e,fun _ => (am.2 _ iw).2,fun no => (no e).elim⟩
    exact ⟨_,ak,fun yes => (e yes).elim,fun _ => rfl⟩)
  exact ⟨_,bm,fun i e => map_at am ((read i (V.omega_ord.1 _ nw _ e)).1 e)⟩

end IU13B2.Dyadic.InternalTree.Loom
