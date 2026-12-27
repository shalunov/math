import IU222SwitchTurn
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y Z F : Real M → Real M}

theorem cost_turn (ad : AD M) (y : Symmetry x F) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (p : Region M P) (q : Region M Q)
    (sub : ∀ r, P r → Domain k f n E r)
    (maps : ∀ r, P r → active k f n E F r → Q (turn k f G n F r)) :
    Under (units P) (units Q) := by
  let A := active k f n E F
  let R := fun r => P r ∧ A r
  let Y := turn k f G n F
  have d : Region M R := fun r => (p r).and (activeD h n E y.coded r)
  have u : SignalD M Y := turnD h G n y.coded
  have inv (r) (v : R r) : Y (Y r) = r := (turn_info y o h l v.2).2.2.2
  have ae : AE M (fun r => label k f r < n → Safe E (F (residual k r))) := by
    apply (uniform_iff ad h l (Q:=fun _ r => Safe E (F r))
      (fun _ r => clearD acts _ (y.coded r))).mpr
    exact (y.safe ad o).imp fun _ v _ _ => v
  have b := (raw_law ad (P:=fun r => label k f r < n → Safe E (F (residual k r)))
    (fun r => ((labelD h r).lt (Num.const _)).imp (clearD acts _ (y.coded (residualD k r))))).mp ae
  refine ⟨S (S (S (S (S (S 0))))),fun j => ?_⟩
  simp only [ps,p0]
  have a : Thin (fun r => P r ∧ ¬A r) j :=
    (b j).sub fun r v c => v.2 ⟨sub _ v.1,c (sub _ v.1).1⟩
  apply ll (units_loss p d (fun r => (p r).and (activeD h n E y.coded r).neg)
    (fun r v => if z : A r then .inl ⟨v,z⟩ else .inr ⟨v,z⟩) a)
  apply monoS; apply monoS
  obtain ⟨t,w⟩ := prefix_table ad d u (J:=label k f) (fun r => labelD h r)
    (fun r s v z e => congrArg _ ((inv r v).symm.trans ((congrArg Y e).trans (inv s z)))) j
  let B := fun r => R r ∧ Lookup t (Y r) = label k f r
  have g : Region M B := fun r => (d r).and ((lookupD (Num.const _) (u r)).eq (labelD h r))
  apply ll (units_loss d g (R:=fun r => R r ∧ ¬Lookup t (Y r) = label k f r)
    (fun r => (d r).and ((lookupD (Num.const _) (u r)).eq (labelD h r)).neg)
    (fun r v => if a : Lookup t (Y r) = label k f r then .inl ⟨v,a⟩ else .inr ⟨v,a⟩) w)
  apply monoS; apply monoS
  apply mass_bound ad g q u (fun r v => maps _ v.1.1 v.1.2)
  intro i
  let m := plus (lo t) i
  refine ⟨plus k m,ll (leQ _ _) (leQ _ _),?_⟩
  intro r s v z e
  have c := ((agree_chart h m _ _).mp e).2
  unfold Y at c
  rw [(turn_info y o h l v.1.2).2.1,(turn_info y o h l z.1.2).2.1] at c
  exact (agree_chart h m _ _).mpr ⟨v.2.symm.trans ((congrArg (look (hi t))
    (cyl_eq (e.mono (ll (leP _ _) (leQ _ _))))).trans z.2),(y.levels _ _ _).mp c⟩

end Switch
end IU222FO.Decode
