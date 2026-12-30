import IU13BMountTruthLocal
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

def SameExcept (M : ZFCModel.{0}) (P s t i : M.obj) :=
  ∀ j, M.mem j P → j ≠ i → ∀ y, M.mem y P → graphIn M P s j y → graphIn M P t j y

def AnyRow (M : ZFCModel.{0}) (P D i s : M.obj) :=
  ∃ t, M.mem t P ∧ M.mem t D ∧ SameExcept M P s t i

theorem sameExcept_iff (p : M.isTrans P) (sp : M.mem s P) (tp : M.mem t P)
    (m : M.Map s n A) (mt : M.Map t n A) :
    SameExcept M P s t i ↔ column M n A s t i := by
  constructor
  · intro a
    refine ⟨m,mt,?_⟩
    intro j jn ne
    have e := (m.2 _ jn).2
    have jp := arg_left p sp e
    have yp := edge_mem p sp e
    exact (map_at mt ((graphIn_iff p tp jp yp).mp
      (a j jp ne _ yp ((graphIn_iff p sp jp yp).mpr e)))).symm
  intro a j jp ne y yp g
  have e := (graphIn_iff p sp jp yp).mp g
  have jn := (pair_domain m e).1
  have z := (a.2.2 _ jn ne).symm.trans (map_at m e)
  exact (graphIn_iff p tp jp yp).mpr (z ▸ (mt.2 _ jn).2)

theorem anyRow_iff (p : M.isTrans P) (vp : M.mem V P) (ep : M.mem E P)
    (c : codes M n A V) (sub : M.sub D V) :
    ReadSet M P V E (AnyRow M P D i) ↔ project M n A D i E := by
  have t : ReadSet M P V E (AnyRow M P D i) ↔
      ∀ s, M.mem s E ↔ M.mem s V ∧ ∃ w, M.mem w D ∧ column M n A s w i := by
    apply read_iff p vp ep
    intro s sv
    have u w (d : M.mem w D) := sameExcept_iff (i := i) p (p _ vp _ sv) (p _ vp _ (sub _ d))
      ((c _).mp sv) ((c _).mp (sub _ d))
    exact ⟨fun ⟨w,_,d,g⟩ => ⟨w,d,(u w d).mp g⟩,
      fun ⟨w,d,g⟩ => ⟨w,p _ vp _ (sub _ d),d,(u w d).mpr g⟩⟩
  rw [t]
  exact ⟨fun a s => (a _).trans ⟨And.right,fun ⟨w,d,k⟩ => ⟨(c s).mpr k.1,w,d,k⟩⟩,
    fun a s => (a _).trans ⟨fun ⟨w,d,k⟩ => ⟨(c s).mpr k.1,w,d,k⟩,And.right⟩⟩
end Calculus

end IU13B1.Neeman
