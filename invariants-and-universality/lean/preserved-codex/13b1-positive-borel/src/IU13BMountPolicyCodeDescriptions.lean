import IU13BMountPolicyCodeGap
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

def description (M : ZFCModel.{0}) (S k v C B : M.obj) :=
  M.ordered (M.ordered S (M.ordered k v)) (M.ordered C B)

def Descriptions (M : ZFCModel.{0}) (Trees Γ Codes D : M.obj) :=
  ∀ S k v C B, M.mem S Trees → M.mem k M.omega → M.Map v k Γ → M.sub C Codes → M.sub B Codes →
    M.mem (description M S k v C B) D

theorem descriptions (M : ZFCModel.{0}) (Trees Γ Codes : M.obj) :
    ∃ D, Descriptions M Trees Γ Codes D := by
  obtain ⟨V,v⟩ := Rule5.history_finite_words M Γ
  obtain ⟨X,x⟩ := M.cartesian M.omega V
  obtain ⟨Y,y⟩ := M.cartesian Trees X
  obtain ⟨A,a⟩ := M.cartesian (M.power Codes) (M.power Codes)
  obtain ⟨D,d⟩ := M.cartesian Y A
  exact ⟨D,fun S k t C B old kw tm cc bc => (d _).mpr ⟨_,_,(y _).mpr
    ⟨_,_,old,(x _).mpr ⟨_,_,kw,(v _).mpr ⟨_,kw,tm⟩,rfl⟩,rfl⟩,
    (a _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr cc,(M.laws.power_spec _ _).mpr bc,rfl⟩,rfl⟩⟩

def AtHeight (M : ZFCModel.{0}) (zero Ω Tower Sats α S k v C B : M.obj) :=
  ∃ η U Sat g, η = M.succ α ∧ M.atPair Tower η U ∧ M.atPair Sats η Sat ∧
    M.Map g Ω U ∧ Slots M zero S v k α g ∧ ∀ p, M.mem p B ↔ M.mem p C ∧ M.atPair Sat p g

def Profile (M : ZFCModel.{0}) (zero Ω Tower Sats α z : M.obj) :=
  ∃ S k v C B x y w, w = M.ordered k v ∧ x = M.ordered S w ∧ y = M.ordered C B ∧
    z = M.ordered x y ∧ AtHeight M zero Ω Tower Sats α S k v C B

theorem profile_iff :
    Profile M M.empty M.omega Tower Sats α (description M S k V C B) ↔
      AtHeight M M.empty M.omega Tower Sats α S k V C B := by
  constructor
  · rintro ⟨s,i,t,c,b,_,_,_,rfl,rfl,rfl,h,w⟩
    obtain ⟨a,d⟩ := ordered_inj (M := M) h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) d
    obtain ⟨rfl,j⟩ := ordered_inj (M := M) a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) j
    exact w
  exact fun w => ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,w⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
