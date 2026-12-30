import B2MoveBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open IU13B1.Large IU16410.ZFCModel.Bank13B2
variable {W : ZFCModel.{0}} {κ H : W.obj}
variable (h : Inaccessible W κ) (v : levels W κ H)
local notation "U" => rankModel h v

variable {Q : IU11121.Forcing.Order (rankModel h v).toSets} {G : Set (rankModel h v).obj}
variable {P : Presentation Q} {g₀ : Generic Q G}

theorem cutoff_capture (P : Presentation Q) (g₀ : Generic Q G) (x y : (extension P g₀).obj) :
    ∃ (B α β T : (U).obj) (L : W.obj),
      captures P g₀ x y B α β T ∧ W.mem α.val κ ∧ W.mem β.val κ ∧
      W.sub B.val β.val ∧ W.sub B.val κ ∧ relativeLast W (sharpMarkedDefBase W B.val) κ L := by
  obtain ⟨τ,ρ,ξ,r,s,t⟩ := capture_names P g₀ x y
  obtain ⟨α,X,Y,β,f,B,T,k,c,d,e,m,n,_⟩ :=
    sharp_actual_rank_root_code h v (sharpForcingPacket P τ ρ ξ)
  obtain ⟨L,l⟩ := sharp_marked_stage_exists W B.val κ h.1.1
  exact ⟨B,α,β,T,L,capture_tape P g₀ x y c r s t,d,e,m,n,l⟩

def cutoffMove (W : ZFCModel.{0}) (L B α β : W.obj) (R : W.obj → W.obj → Prop) :=
  (∀ s t : Nat → W.obj, (∀ i, R (s i) (t i)) → ∀ φ,
    sharpClassSat W.mem (fun z => W.mem z L) s φ ↔
    sharpClassSat W.mem (fun z => W.mem z L) t φ) ∧
  R B B ∧ R α α ∧ R β β ∧ ∀ i, W.mem i α → R i i

theorem cutoff_moves {B α β : (U).obj} {L : W.obj} {R : W.obj → W.obj → Prop}
    (l : relativeLast W (sharpMarkedDefBase W B.val) κ L)
    (r : cutoffMove W L B.val α.val β.val R) :
    ordMove U B α β (fun i j => R i.val j.val) := by
  refine ⟨?_,r.2.1,r.2.2.1,r.2.2.2.1,fun i m => r.2.2.2.2 i.val m⟩
  intro s t d φ
  exact (cutoff_truth h v B L l s φ).trans
    ((r.1 _ _ d φ).trans (cutoff_truth h v B L l t φ).symm)

theorem cutoff_moves_generic {x y : (extension P g₀).obj} {B α β T : (U).obj}
    {L : W.obj} {R : W.obj → W.obj → Prop} (a : captures P g₀ x y B α β T)
    (l : relativeLast W (sharpMarkedDefBase W B.val) κ L)
    (r : cutoffMove W L B.val α.val β.val R)
    (s t : Nat → (extension P g₀).obj)
    (q : ∀ i, movesValue P g₀ T (fun i j => R i.val j.val) (s i) (t i)) (φ : Formula) :
    sharpClassSat (extension P g₀).mem (sharpMarkedGenericImage P g₀ B) s φ ↔
      sharpClassSat (extension P g₀).mem (sharpMarkedGenericImage P g₀ B) t φ := by
  obtain ⟨_,_,_,_,_,_,_,c⟩ := a.data
  exact c.lift (cutoff_moves h v l r) g₀ s t q φ

end IU13B2.Dyadic.InternalTree.Loom
