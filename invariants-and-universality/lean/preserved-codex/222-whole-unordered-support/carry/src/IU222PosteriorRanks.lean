import IU222DepthTests
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q : Real M → Prop} {X Y : Real M → Real M}
  {T : N M → Real M → Prop} {i j a b : N M}

def rankAt (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i b j : N M) (r : Real M) := minim (fun a => ¬Predicts P X Y T i a b j r)

theorem rankD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i b : N M) : Indices M (rankAt P X Y T i b) := by
  intro Γ A j r u v
  exact minD (P:=fun z a => ¬Predicts P X Y T i a b (j z) (r z))
    (predictsD p x y t (Num.const _) (Num.norm (V.last _)) (Num.const _) u.up v.up).neg

theorem rank_fixed {r s : Real M} (e : Y r = Y s) (g : Agree (X r) (X s) j) :
    rankAt P X Y T i b j r = rankAt P X Y T i b j s := by
  simp only [rankAt,Predicts,e,cyl_eq g]

theorem rank_spec (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i b j : N M) (r : Real M) :
    Smallest (fun a => ¬Predicts P X Y T i a b j r) (rankAt P X Y T i b j r) ∧
      rankAt P X Y T i b j r ≤ b := by
  have h : ¬Predicts P X Y T i b b j r := by
    rintro ⟨c,d,m,e,u⟩
    let C := Cell P X Y (Cyl (X r) j) (Cyl (Y r) m)
    have g : Region M C := fun r => cellDef p x y (Num.const _) (Num.const _) r
    have a := ratio_unit (P:=fun r => C r ∧ T i r) (Q:=C)
      (fun r => (g r).and (t (Num.const _) r)) g (fun _ => And.left) (u m (refl _))
    exact nlt (wt_monoR b (.inr a)) e
  have v := min_spec (P:=fun a => ¬Predicts P X Y T i a b j r)
    (fun a => (predictsD p x y t (Num.const _) a (Num.const _) (Num.const _) (RV.const _)).neg)
    ⟨b,h⟩
  exact ⟨v,(total _ _).resolve_right fun l => v.2 b l h⟩

theorem rank_lower (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (q : Region M Q) (h : AtDepth P X Y j Q)
    (e : ∀ r, Q r → rankAt P X Y T i b j r = a) :
    Under (timesCost a (units Q)) (addCost (timesCost b (testCost (T i) Q)) (units Q)) := by
  rcases casesN a with rfl|⟨a,rfl⟩
  · exact exact_under fun k => by rw [timesCost,wt_zero]; exact zle _
  have c : MassLE Q (fun r => Q r ∧ T i r) a b := by
    apply depth_lower ad p x y t q h
    intro r u
    exact not_not.mp ((rank_spec p x y t i b j r).1.2 a (by rw [e _ u]; exact next _))
  exact (exact_under fun k => .inl (wt_s a (units Q k))).trans
    ((mass_under c).add (under_refl (units Q)))

theorem rank_upper (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (q : Region M Q) (h : AtDepth P X Y j Q)
    (e : ∀ r, Q r → rankAt P X Y T i b j r = a) :
    Under (timesCost b (testCost (T i) Q)) (timesCost a (units Q)) := by
  apply mass_under
  apply depth_upper ad p x y t q h
  intro r u
  rw [← e r u]
  exact (rank_spec p x y t i b j r).1.1

end IU222FO.Decode
