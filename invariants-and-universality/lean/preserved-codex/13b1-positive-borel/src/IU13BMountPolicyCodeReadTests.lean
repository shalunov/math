import IU13BMountPolicyCodeWide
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

variable {η bank : M.obj}

def Switches (M : ZFCModel.{0}) (T Payload High Cap bank : M.obj) :=
  (∀ w q, M.mem w T → M.mem q M.omega → ∀ p c, M.atPair bank q (M.ordered p c) →
    (M.atPair High w q ↔ M.mem p (M.app Payload w)) ∧
    (M.atPair Cap w q ↔ M.mem c (M.app Payload w)))

theorem switches (M : ZFCModel.{0}) (T Payload bank Raw Free δ Window Codes : M.obj)
    (sc : Schedule M δ Raw Free Window Codes bank) (pm : M.Map Payload T (M.power Codes)) :
    ∃ High Cap, Switches M T Payload High Cap bank := by
  obtain ⟨A,r⟩ := M.relate T M.omega (push bank (M.env Payload))
    (fun s => ∃ pair p c P, M.atPair (s 2) (s 1) pair ∧ pair = M.ordered p c ∧ M.atPair (s 3) (s 0) P ∧ M.mem p P)
    (by sets16410)
  obtain ⟨B,t⟩ := M.relate T M.omega (push bank (M.env Payload))
    (fun s => ∃ pair p c P, M.atPair (s 2) (s 1) pair ∧ pair = M.ordered p c ∧ M.atPair (s 3) (s 0) P ∧ M.mem c P)
    (by sets16410)
  refine ⟨A,B,?_⟩
  intro w q wt qw p c h
  obtain ⟨_,_,_,uniq,_⟩ := sc _ qw
  have eq p' c' (h' : M.atPair bank q (M.ordered p' c')) :=
    ordered_inj (M := M) ((uniq _ h').trans (uniq _ h).symm)
  rw [r.2 _ _ wt qw,t.2 _ _ wt qw]
  refine ⟨⟨?_,fun m => ⟨_,p,c,_,h,rfl,(pm.2 _ wt).2,m⟩⟩,⟨?_,fun m => ⟨_,p,c,_,h,rfl,(pm.2 _ wt).2,m⟩⟩⟩
  all_goals
    change (∃ pair p' c' P, M.atPair bank q pair ∧ pair = M.ordered p' c' ∧ M.atPair Payload w P ∧ _) → _
    rintro ⟨_,p',c',P,h',rfl,wp,mem⟩
    obtain ⟨rfl,rfl⟩ := eq p' c' h'
    rw [map_at pm wp]
    exact mem

theorem Equipped.plain (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w (M.succ q))
    (pc : M.mem p a₀.codes) (pl : Plain M a₀.rawStock a₀.free M.empty q p) : M.mem p (M.app e.lang w) := by
  obtain ⟨⟨c,_,eq⟩,_,rfl,s⟩ := pl
  exact (e.langs _ _ _ wt (e.dm.2 _ wt).2 ar _).mpr
    ⟨⟨pc,c,_,eq,fun _ _ h => (M.laws.empty_spec _ h).elim⟩,s⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
