import IU222Penalty
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


theorem off_cost (ad : AD M) (q : Region M Q) (u : Region M U) (f : IndexD M F)
    (l : b ≤ n) (v : ∀ r, Q r → F r = b) :
    Under (timesCost b (units (fun r => Q r ∧ ¬ U r))) (layers (off U F) n Q) := by
  have j : Region M (fun r => Q r ∧ ¬U r) := fun r => (q r).and (u r).neg
  have h : Region M (fun r => Q r ∧ U r) := fun r => (q r).and (u r)
  have e := (layers_ad ad (offD u f) n).split (P:=fun r => Q r ∧ U r) (Q:=fun r => Q r ∧ ¬U r) h j q
    (fun _ v g => g.2 v.2) (fun r => ⟨fun v =>
      if h : U r then .inl ⟨v,h⟩ else .inr ⟨v,h⟩,fun v => v.elim And.left And.left⟩)
  refine (exact_under ?_).trans e.2
  intro k
  rw [addCost,layers_constant (P:=fun r => Q r ∧ ¬U r) (offD u f) j l
    (fun r y => by rw [off,ite_eq_right y.2,v r y.1])]
  exact leQ _ _

theorem bill_piece (ad : AD M) (q : Region M Q) (u : Region M U) (f : IndexD M F) (t : IndexD M J)
    (l : b ≤ n) (v : ∀ r, Q r → F r = b) (w : a ≤ z) (y : ∀ r, Q r → J r = a)
    (e : Under (timesCost z (testCost U Q)) (timesCost a (units Q))) :
    Under (layers (bill z J F) (weighted z n) Q) (timesCost z (layers (off U F) n Q)) := by
  have h := (complement_charge ad q u w e).scale b
  refine (exact_under ?_).trans (h.trans ((exact_under ?_).trans ((off_cost ad q u f l v).scale z)))
  · intro k
    rw [layers_constant (billD z t f) q (ll (wt_monoL b (rest_le w)) (wt_monoR z l))
      (fun r j => by rw [bill,y _ j,v _ j]),timesCost,timesCost,wt_comm _ b,wt_assoc]
    exact refl _
  intro k
  unfold timesCost
  rw [← wt_assoc,wt_comm b z,wt_assoc]
  exact refl _

theorem penalty_charge (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i z j : N M) (f : IndexD M F) (l : ∀ r, F r ≤ n)
    (e : Known P X Y j F) :
    Under (layers (bill z (rankAt P X Y T i z j) F) (weighted z n) P)
      (timesCost z (layers (off (T i) F) n P)) := by
  let J := rankAt P X Y T i z j
  have a : Region M (T i) := fun r => t (Num.const _) r
  have v : IndexD M J := fun r => rankD p x y t i z (Num.const _) r
  have g := layers_ad ad (billD z v f) (weighted z n)
  have h := multiply_ad (layers_ad ad (offD a f) n) z
  apply charge_partition g h p f (fun r _ => l r)
  intro b u
  have q : Region M (fun r => P r ∧ F r = b) := fun r => (p r).and ((f r).eq (Num.const _))
  apply charge_partition g h q v (fun r _ => (rank_spec p x y t i z j r).2)
  intro c w
  let A := fun r => (P r ∧ F r = b) ∧ J r = c
  have s : Region M A := fun r => (q r).and ((v r).eq (Num.const _))
  have r : AtDepth P X Y j A := by
    refine ⟨fun _ k => k.1.1,fun r s u l d h => ?_⟩
    have B : J r = J s := rank_fixed d h
    unfold A
    rw [e _ _ u l d h,B]
    simp [u,l]
  exact bill_piece ad s a f v u (fun _ j => j.1.2) w (fun _ j => j.2)
    (rank_upper ad p x y t s r (i:=i) (b:=z) (a:=c) (fun _ j => j.2))

end Stopping
end IU222FO.Decode
