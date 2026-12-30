import IU13BMountPolicyCodeRegister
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

variable {Requests : M.obj} (reg : Registry M Raw Free z Window Codes Requests Marks)
include reg

theorem Registry.read (qw : M.mem q M.omega) (sm : M.Map s q M.two) (tm : M.Map t q M.omega) :
    let p := M.app Marks (M.ordered s t)
    M.atPair Marks (M.ordered s t) p ∧ M.mem p Codes ∧ Rule5FreeInPrefix M Free p (M.succ q) ∧
    (∀ B d, M.mem (M.ordered s t) B → Rule5.ordinaryFrozenLanguagePair M B d p) ∧
    ∀ U Sat, M.atPair Window U Sat → ∀ g, M.Map g M.omega U →
      (M.atPair Sat p g ↔ Current.NodeAt M q s t g) := by
  have req := (reg.1 _).mpr ⟨q,s,t,rfl,qw,sm,tm⟩
  obtain ⟨c,_,_,n,a,b,_,_,rfl,rfl,eq,e,_,am,_,rfl,dep,sound⟩ := reg.2.2 _ req
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  have nq : n = q := by
    apply M.laws.ext
    intro i
    exact ⟨fun h => (pair_domain sm (am.2 _ h).2).1,fun h => (pair_domain am (sm.2 _ h).2).1⟩
  subst n
  refine ⟨(reg.2.1.2 _ req).2,(reg.2.1.2 _ req).1,dep,?_,
    fun _ _ us _ gm => (sound _ _ us _ gm).trans evaluates⟩
  intro B d kb
  refine ⟨c,names M z (M.ordered s t),eq,?_⟩
  intro j y jy
  rw [(name_read.mp jy).2]
  exact .inl kb

theorem Registry.payload (qw : M.mem q M.omega) (sm : M.Map s q M.two) (tm : M.Map t q M.omega)
    (us : M.atPair Window U Sat) (gm : M.Map g M.omega U)
    (truth : typeTruth M C Sat g (M.app Payload u)) :
    ActualPayloadNode M Payload Marks u s t ↔
      M.mem (M.app Marks (M.ordered s t)) C ∧ Current.NodeAt M q s t g := by
  obtain ⟨p,_,_,_,a⟩ := reg.read qw sm tm
  constructor
  · rintro ⟨mark,pm,mb⟩
    rw [←map_at reg.2.1 pm] at mb
    exact ((truth _).mp mb).imp_right (a _ _ us _ gm).mp
  exact fun h => ⟨_,p,(truth _).mpr ⟨h.1,(a _ _ us _ gm).mpr h.2⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
