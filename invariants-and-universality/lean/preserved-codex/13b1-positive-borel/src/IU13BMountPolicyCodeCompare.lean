import IU13BMountPolicyCodeMeasure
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

theorem ordinal_code (i : Nat) : Rule5.Scope.codesIn (fun V _ r => V.Ordinal (r i)) := by
  apply Rule5.Scope.changeCode (Rule5.Scope.BoundOrdinal_code i)
  intro V H r
  exact ⟨fun ⟨t,u,l⟩ => ⟨t,u,fun x y a b => l x a y b⟩,
    fun ⟨t,u,l⟩ => ⟨t,u,fun x a y b => l x y a b⟩⟩

theorem next_code (i j : Nat) : Rule5.Scope.codesIn (fun V _ r => r j = V.succ (r i)) := by
  apply Rule5.Scope.changeCode (Rule5.Scope.ciAnd (Rule5.Scope.ciSub i j) (Rule5.Scope.ciAnd (Rule5.Scope.ciMem i j)
    (Rule5.Scope.ciBall j (Rule5.Scope.ciOr (Rule5.Scope.ciMem 0 (i+1)) (Rule5.Scope.ciEq 0 (i+1))))))
  intro V H r
  change (V.sub (r i) (r j) ∧ V.mem (r i) (r j) ∧
    ∀ x, V.mem x (r j) → V.mem x (r i) ∨ x = r i) ↔ _
  constructor
  · rintro ⟨s,t,w⟩
    exact V.laws.ext _ _ fun x => (Iff.intro (w x) (fun h => h.elim (s x) fun eq => eq.symm ▸ t)).trans
      (V.mem_succ _ _).symm
  intro e
  rw [e]
  exact ⟨fun _ h => below_top h,at_top _ _,fun _ h => (V.mem_succ _ _).mp h⟩

def Tall (M : ZFCModel.{0}) (U δ x b : M.obj) :=
  M.Ordinal b ∧ M.mem δ b ∧ BoundBy M U x b

def Latest (M : ZFCModel.{0}) (U b : M.obj) :=
  M.Ordinal b ∧ MaxOrdinal M U (M.succ (M.succ b))

theorem tall_code (d x b : Nat) : Rule5.Scope.codesIn (fun V H r => Tall V H (r d) (r x) (r b)) :=
  Rule5.Scope.ciAnd (ordinal_code b) (Rule5.Scope.ciAnd (Rule5.Scope.ciMem d b) (boundBy_code x b))

theorem latest_code (b : Nat) : Rule5.Scope.codesIn (fun V H r => Latest V H (r b)) := by
  have peak := Rule5.Scope.ciAnd (ordinal_code 0) (Rule5.Scope.ciAll (Rule5.Scope.ciImp (ordinal_code 0) (Rule5.Scope.ciOr (Rule5.Scope.ciEq 0 1) (Rule5.Scope.ciMem 0 1))))
  obtain ⟨φ,hφ⟩ := Rule5.Scope.ciAnd (ordinal_code b) (Rule5.Scope.ciSome (Rule5.Scope.ciAnd (next_code (b+1) 0)
    (Rule5.Scope.ciSome (Rule5.Scope.ciAnd (next_code 1 0) peak))))
  refine ⟨φ,?_⟩
  intro V H tr r hr
  apply (hφ V H tr r hr).trans
  change (V.Ordinal (r b) ∧ ∃ s, V.mem s H ∧ s = V.succ (r b) ∧ ∃ t, V.mem t H ∧
    t = V.succ s ∧ V.Ordinal t ∧ ∀ x, V.mem x H → V.Ordinal x → x = t ∨ V.mem x t) ↔ _
  constructor
  · rintro ⟨o,s,_,rfl,t,m,rfl,a,h⟩
    exact ⟨o,a,m,h⟩
  rintro ⟨o,a,m,h⟩
  exact ⟨o,_,tr _ m _ (at_top _ _),rfl,_,m,rfl,a,h⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
