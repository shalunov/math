import IU13BMountWitnessKit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

def Keys (N : ZFCModel.{0}) (D : N.obj) (F : N.obj → N.obj) :=
  ∃ R, ∀ q K, N.mem q N.omega → N.mem K D → (N.atPair R q K ↔ K = F q)

theorem keys_root (M : ZFCModel.{0}) (D : M.obj) : Keys M D (fun q => q) := by
  obtain ⟨R,h⟩ := M.relate M.omega D (M.env D) (fun r => r 1 = r 0) (by sets16410)
  exact ⟨R,h.2⟩

theorem Keys.extend {F : M.obj → M.obj} (step : Keys M D F) (tr : M.isTrans D) (x : M.obj) :
    Keys M D (fun q => M.ordered x (F q)) := by
  obtain ⟨R,h⟩ := step
  obtain ⟨P,j⟩ := M.relate M.omega D (push D (push x (M.env R)))
    (fun r => ∃ t, M.mem t (r 2) ∧ r 1 = M.ordered (r 3) t ∧ M.atPair (r 4) (r 0) t)
    (by sets16410)
  refine ⟨P,?_⟩
  intro q K qw kd
  apply (j.2 _ _ qw kd).trans
  constructor
  · rintro ⟨t,td,eq,atR⟩
    exact eq.trans (congrArg (M.ordered x) ((h _ _ qw td).mp atR))
  intro eq
  have td := (ordered_parts tr (show M.mem (M.ordered x (F q)) D from by rw [← show K = M.ordered x (F q) from eq]; exact kd)).2
  exact ⟨_,td,eq,(h _ _ qw td).mpr rfl⟩

theorem keys_all (a₀ : Materials M δ W θ Tower νL Pool Par) :
    Keys M (M.app W δ) (key a₀) := by
  have tr := a₀.stages.trans a₀.inc.1.1 (at_top _ _)
  have b := keys_root M (M.app W δ)
  exact (((((((((((((((b).extend tr a₀.enc).extend tr a₀.F).extend tr a₀.rawStock).extend tr a₀.main).extend tr a₀.var).extend tr Par).extend tr (tag M 7)).extend tr (tag M 6)).extend tr (tag M 5)).extend tr (tag M 4)).extend tr (tag M 3)).extend tr M.two).extend tr M.one).extend tr M.empty).extend tr M.omega

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
