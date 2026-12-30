import IU13BMountWitnessChoice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

open HullCode.Book

def RowWitness (M : ZFCModel.{0}) (P E s i y : M.obj) :=
  ∃ t, M.mem t P ∧ M.mem t E ∧ SameExcept M P s t i ∧ graphIn M P t i y

theorem rowWitness_adm (M : ZFCModel.{0}) (E s i y : Nat) (he : E < 24)
    (hs : s < 24) (hi : i < 24) (hy : y < 24) :
    Adm M (fun P v => RowWitness M P (v E) (v s) (v i) (v y)) := by
  have u := graphIn_adm_wide M 30 s 25 26 (by omega) (by decide) (by decide)
  have v := graphIn_adm_wide M 30 24 25 26 (by decide) (by decide) (by decide)
  have a := (((equal M 25 i).neg).imp ((u.imp v).all 26)).all 25
  have t := graphIn_adm_wide M 30 24 i y (by decide) (by omega) (by omega)
  refine ((member M 24 E).and (a.and t)).some 24 |>.congr ?_
  intro X f
  simp [RowWitness,SameExcept,Function.update,show E ≠ 24 by omega,
    show s ≠ 24 by omega,show i ≠ 24 by omega,show y ≠ 24 by omega,
    show i ≠ 25 by omega,show s ≠ 25 by omega,show s ≠ 26 by omega]

theorem rowWitness_iff (p : M.isTrans P) (sp : M.mem s P) (ep : M.mem E P)
    (ip : M.mem i P) (yp : M.mem y P) (ms : M.Map s n A)
    (mt : ∀ t, M.mem t E → M.Map t n A) :
    RowWitness M P E s i y ↔ ∃ t, M.mem t E ∧ column M n A s t i ∧ M.atPair t i y := by
  constructor
  · rintro ⟨t,tp,u,v,g⟩
    exact ⟨t,u,(sameExcept_iff p sp tp ms (mt _ u)).mp v,(graphIn_iff p tp ip yp).mp g⟩
  rintro ⟨t,u,v,g⟩
  have tp := p _ ep _ u
  exact ⟨t,tp,u,(sameExcept_iff p sp tp ms (mt _ u)).mpr v,(graphIn_iff p tp ip yp).mpr g⟩
end Calculus
end IU13B1.Neeman
