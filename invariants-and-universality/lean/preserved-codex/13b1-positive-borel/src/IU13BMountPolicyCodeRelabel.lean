import IU13BMountPolicyCodeLower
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

variable {σ d₁ d₂ η args : M.obj}

theorem relabel {𝓔 : ZFCModel.{0}} (ι : Inclusion M 𝓔) {label : 𝓔.obj}
    (lm : 𝓔.Map label 𝓔.omega (ι.j Γ)) (v₀ : M.Map X k Γ) (v₁ : M.Map V (M.succ k) Γ)
    (s₀ : 𝓔.sub (ι.j X) label) (s₁ : 𝓔.sub (ι.j V) label) :
    ∀ i, M.mem i k → M.app X i = M.app V i := by
  intro i ik
  apply ι.inj
  have a := map_at lm (s₀ _ ((ι.graph _ _ _).mpr (v₀.2 _ ik).2))
  have b := map_at lm (s₁ _ ((ι.graph _ _ _).mpr (v₁.2 _ (below_top ik)).2))
  exact a.symm.trans b

theorem align_shift (kw : M.mem k M.omega) (v₀ : M.Map X k Γ) (v₁ : M.Map V (M.succ k) Γ)
    (matchAt : ∀ i, M.mem i k → M.app X i = M.app V i)
    (gm : M.Map g M.omega U) (hm : M.Map h M.omega H)
    (tu : NativeRule6Tuple M Tree X k α g) (new : NativeRule6Tuple M Tree V k β h)
    (p : Perm M (M.succ (M.succ k)) σ)
    (front : ∀ i, M.mem i (M.succ k) → M.app args i = M.app g i)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app args (M.app σ i))
    (last : M.app args (M.succ k) = β) :
    ∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app h (M.app σ i) := by
  intro i ii
  rw [order _ ii]
  rcases (M.mem_succ _ _).mp (p.1.2 _ ii).1 with lt|eq
  · rw [front _ lt]
    generalize e : M.app σ i = b at lt ⊢
    rcases M.pred b (M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ lt) with rfl|⟨j,_,rfl⟩
    · rw [map_at gm tu.1,map_at hm new.1]
    have jk := pred_lt kw lt
    rw [map_at gm (tu.2.1 _ _ jk (v₀.2 _ jk).2),
      map_at hm (new.2.1 _ _ jk (v₁.2 _ (below_top jk)).2),matchAt _ jk]
  rw [eq,last,map_at hm new.2.2]

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
