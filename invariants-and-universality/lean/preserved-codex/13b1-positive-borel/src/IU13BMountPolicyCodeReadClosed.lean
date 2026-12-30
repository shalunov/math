import IU13BMountPolicyCodeScopedOps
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

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

theorem read_closed (sx : codes M n X S) (ry : codes M n Y R)
    (xu : M.sub X U) (yu : M.sub Y U)
    (family : Rule5.Scope.Family M U n S R (M.power S) (M.power R) H) :
    ∃ F, Closed M n X Y S R F ∧
      ∀ d e, M.atPair F d e → M.mem d (M.power S) ∧ M.mem e (M.power R) ∧ M.atPair H d e := by
  obtain ⟨F,rel,c⟩ := least_scoped_family M U n S R (M.power S) (M.power R)
  have sub (d e : M.obj) (de : M.atPair F d e) : M.mem d (M.power S) ∧ M.mem e (M.power R) := by
    obtain ⟨_,_,a,b,eq⟩ := rel.1 _ de
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨a,b⟩
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j ni nj d e pair
    rcases pair with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨dp,l⟩ := scoped_eq sx xu ni nj a
      obtain ⟨ep,r⟩ := scoped_eq ry yu ni nj b
      exact c.1 _ dp _ ep _ ni _ nj (.inl ⟨l,r⟩)
    obtain ⟨dp,l⟩ := scoped_mem sx xu ni nj a
    obtain ⟨ep,r⟩ := scoped_mem ry yu ni nj b
    exact c.1 _ dp _ ep _ ni _ nj (.inr ⟨l,r⟩)
  · intro d e de l r a b
    obtain ⟨dp,ep⟩ := sub _ _ de
    exact c.2.1 _ dp _ ep l ((M.laws.power_spec _ _).mpr (fun _ h => ((a _).mp h).1))
      r ((M.laws.power_spec _ _).mpr (fun _ h => ((b _).mp h).1))
      de (fun _ _ => a _) (fun _ _ => b _)
  · intro d e l r de lr p q a b
    obtain ⟨dp,ep⟩ := sub _ _ de
    obtain ⟨lp,rp⟩ := sub _ _ lr
    have ps : M.sub p S := fun _ h => (M.laws.power_spec _ _).mp dp _ ((a _).mp h).1
    have qr : M.sub q R := fun _ h => (M.laws.power_spec _ _).mp ep _ ((b _).mp h).1
    exact c.2.2.1 _ dp _ ep _ lp _ rp _ ((M.laws.power_spec _ _).mpr ps)
      _ ((M.laws.power_spec _ _).mpr qr) de lr (fun _ _ => a _) (fun _ _ => b _)
  · intro i ni d e de l r a b
    obtain ⟨dp,ep⟩ := sub _ _ de
    obtain ⟨lp,x⟩ := scoped_project sx xu dp a
    obtain ⟨rp,y⟩ := scoped_project ry yu ep b
    exact c.2.2.2 _ dp _ ep _ lp _ rp _ ni de x y
  intro d e de
  obtain ⟨dp,ep⟩ := sub _ _ de
  exact ⟨dp,ep,(rel.2 _ _ dp ep).mp de _ family⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
