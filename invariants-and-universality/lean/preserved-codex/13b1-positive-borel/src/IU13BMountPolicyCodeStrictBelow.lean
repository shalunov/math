import IU13BMountPolicyCodeTransport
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

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

variable {e : Equipped a₀ Tree Subtype High Cap}

def RealizedBelow (e : Equipped a₀ Tree Subtype High Cap) (k w α a : M.obj) :=
  ∃ η args σ f, M.mem η α ∧ M.mem δ η ∧ M.Map args (M.succ (M.succ k)) (M.app Tower η) ∧
    M.Map f M.omega (M.app Tower η) ∧ Perm M (M.succ (M.succ k)) σ ∧
    (∀ i, M.mem i (M.succ k) → M.app args i = M.app a i) ∧
    (∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app args (M.app σ i)) ∧
    typeTruth M (M.app e.lang w) (M.app a₀.sats η) f (M.app e.payload w)

theorem full_identity (M : ZFCModel.{0}) (R : M.obj) :
    ∃ f, Perm M R f ∧ ∀ i, M.mem i R → M.app f i = i := by
  obtain ⟨f,r⟩ := M.relate R R (M.env R) (fun s => s 1 = s 0) (by sets16410)
  change M.Rel R R f (fun i j => j = i) at r
  obtain ⟨fm,read⟩ := r.map (fun _ hi => ⟨_,hi,rfl,fun _ _ e => e⟩)
  refine ⟨f,⟨fm,?_,?_⟩,read⟩
  · intro i j ir jr eq
    exact (read i ir).symm.trans (eq.trans (read j jr))
  intro i ir
  exact ⟨i,ir,read i ir⟩

theorem OddComparison.below (cmp : OddComparison e νH k X s t u d x τ w g h)
    (gap : M.mem (M.succ (triple M νL)) νH) (ht : M.mem (M.succ νH) (M.succ θ))
    (kw : M.mem k M.omega) (vm : M.Map X k Γ)
    (pad : NativePaddedDcpPrefix M (M.app Tower νH) M.omega M.empty (M.succ k) g a) :
    RealizedBelow e k w νH a := by
  have ho := ord_mem a₀.ord (below_le a₀.ord ht (at_top _ _))
  have lt := ho.1 _ gap _ (at_top _ _)
  have b := below_top (below_le a₀.ord (below_top (below_le a₀.ord ht (at_top _ _))) lt)
  obtain ⟨Z,zm,za,_⟩ := e.row cmp.ready cmp.arity b cmp.lowerMap cmp.lowerTruth
  obtain ⟨σ,pr,ident⟩ := full_identity M (M.succ (M.succ k))
  refine ⟨_,Z,σ,h,lt,below_top (below_top (below_top a₀.high)),zm,cmp.lowerMap,pr,?_,?_,cmp.lowerTruth⟩
  · intro i hi
    obtain ⟨v,gv,av⟩ := pad.2.1 i hi
    rw [za _ (below_top hi),map_at pad.1 av,←map_at cmp.upperMap gv]
    rcases M.pred _ (M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ hi) with rfl|⟨j,_,rfl⟩
    · exact (map_at cmp.lowerMap cmp.lowerTuple.1).trans (map_at cmp.upperMap cmp.upperTuple.1).symm
    have jk := below_le (ord_mem M.omega_ord kw) hi (at_top _ _)
    have val := (vm.2 _ jk).2
    exact (map_at cmp.lowerMap (cmp.lowerTuple.2.1 _ _ jk val)).trans
      (map_at cmp.upperMap (cmp.upperTuple.2.1 _ _ jk val)).symm
  intro i hi
  rw [ident _ hi,za _ hi]

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
