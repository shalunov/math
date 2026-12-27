import IU222DirectionTest
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


def Coherent (F : Real M → N M → N M → Prop) (n d : N M) (r : Real M) :=
  ∀ a s t, Same F n d r s t ↔ Same F n d (act a r) s t

theorem one_test (ad : AD M) (o : Obstruction x n G C E) (f : Fixed G E n b d F)
    (a : N M) (s t : Real M) :
    AE M (fun r => Same F n d r s t ↔ Same F n d (act a r) s t) := by
  let P := fun r => Safe E r ∧ Same F n d r s t
  have g : Region M P := fun v => (clearD acts _ v).and
    (sameD f.coded _ _ v (RV.const s) (RV.const t))
  have h := (safe_code ad o.small).1
  rcases tail_zero_one ad g (fun _ _ y => stable_test o f y) with l|l
  · exact (l.both (ae_act ad g l a)).imp fun _ w => ⟨fun _ => w.2.2,fun _ => w.1.2⟩
  have q : Region M (fun r => ¬P r) := fun r => (g r).neg
  apply ((l.both (ae_act ad q l a)).both h).imp
  intro r w
  exact ⟨fun z => (w.1.1 ⟨w.2,z⟩).elim,fun z =>
    (w.1.2 ⟨(safe_iff E r a).mpr w.2,z⟩).elim⟩

theorem coherent_ae (ad : AD M) (o : Obstruction x n G C E) (f : Fixed G E n b d F) :
    AE M (Coherent F n d) := by
  let Q := fun (a : N M) r =>
    Same F n d r (unword (lo (hi a))) (unword (hi (hi a))) ↔
    Same F n d (act (lo a) r) (unword (lo (hi a))) (unword (hi (hi a)))
  have q : ChoiceDef M Q := by
    intro Γ A i r a v
    let u := unwordD a.hi.lo
    let w := unwordD a.hi.hi
    exact (sameD f.coded _ _ v u w).iff (sameD f.coded _ _ (acts a.lo v) u w)
  apply (codes_ae ad q (fun _ => one_test ad o f _ _ _)).imp
  intro r w a s t
  have v := w (cp a (cp (Cyl s d) (Cyl t d)))
  simp only [Q,lo_cp,hi_cp,Same,← cyl_eq (agreeCyl (unword_cyl (Cyl s d))),
    ← cyl_eq (agreeCyl (unword_cyl (Cyl t d)))] at v
  exact v

theorem symmetric_at (o : Obstruction x n G C E) (f : Fixed G E n b d F)
    (z : Safe E r) (u : Coherent F n d r) : Symmetric d (Same F n d r) where
  coded := fun x y => sameD f.coded _ _ (RV.const _) x y
  refl := fun e _ _ => by rw [cyl_eq e]
  swap := fun g i h => (g i h).symm
  chain := fun g y i h => (g i h).trans (y i h)
  moves := by
    intro p q s t h l ne v
    let a := commandAt b d p q 0
    apply (u a _ _).mpr
    have g := (safe_edge x z a).1
    have A : act a = shear b d p q 0 := act_shear h l b 0
    rw [A] at g ⊢
    intro i m
    let j := mate G n (shear b d p q 0 r) r i
    have c : j < n := (matching o g.rev m).1
    have y := fun w => f.skew r j z c p q h l ne w
    have e := ((y s).symm.trans (v j c)).trans (y t)
    dsimp only [j] at e
    rwa [inverse_match o g.rev m] at e

end Directions
end IU222FO.Decode
