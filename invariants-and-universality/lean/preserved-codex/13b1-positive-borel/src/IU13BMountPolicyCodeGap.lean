import IU13BMountPolicyCodeCofinalColor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {μ ν D₀ D₁ νL νH Worlds Lang Payload : M.obj}

theorem spaced_collision (reg : M.Cofinality θ θ) (wt : M.mem M.omega θ)
    (small : M.mem μ θ) (number : M.Map d C μ) (inj : M.InjOn d C)
    (paint : M.Map f θ C) (start : M.mem ν θ) :
    ∃ l r, M.mem ν l ∧ M.mem l θ ∧ M.mem (M.succ (triple M l)) r ∧ M.mem r θ ∧
      M.app f l = M.app f r := by
  obtain ⟨z,_,again⟩ := unbounded_value reg wt small number inj paint
  obtain ⟨l,lt,vl,fl⟩ := again _ start
  have step := regular_limit reg wt
  obtain ⟨r,rt,lr,fr⟩ := again _ (step _ (step _ (step _ (step _ lt))))
  exact ⟨l,r,vl,lt,lr,rt,(map_at paint fl).trans (map_at paint fr).symm⟩

theorem color_room (o : M.Ordinal ν) (C : M.obj) :
    ∃ μ d θ, M.Map d C μ ∧ M.InjOn d C ∧ M.Cofinality θ θ ∧ M.mem μ θ ∧ M.mem ν θ := by
  obtain ⟨μ,om,d,num,inj,_⟩ := M.laws.choice C
  rcases ord_compare om o with l|l
  · obtain ⟨θ,reg,mt⟩ := Derived.regular_room om
    refine ⟨μ,d,θ,num,inj,reg,mt,?_⟩
    by_contra bad
    have nd := (ord_compare o reg.1.1).resolve_right bad
    exact not_self M μ (l _ (nd _ mt))
  obtain ⟨θ,reg,nt⟩ := Derived.regular_room o
  exact ⟨μ,d,θ,num,inj,reg,reg.1.1.1 _ nt _ l,nt⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
