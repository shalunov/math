import IU13BMountPolicyCodeUniform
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

theorem dictionary (book : AddressBook M EncName Var namedδ) (fn : FiniteNames M EncName Pool Names)
    (gl : ∀ j x, M.atPair Global j x ↔ j = namedδ ∧ x = δ) (kp : M.mem key Pool) :
    let z := M.app EncName M.empty
    let dict := names M z key
    M.mem dict Names ∧ Variables M Var dict Global ∧ Constant M Var dict Global key := by
  let z := M.app EncName M.empty
  have addr := (book.enc.2 _ M.laws.infinity.1.1).2
  have avoid := book.privateVar _ _ addr
  have other := book.privateGlobal _ _ addr
  refine ⟨(fn _).mpr ⟨M.one,_,M.laws.infinity.1.2 _ M.laws.infinity.1.1,name_map kp,?_⟩,?_,
    ⟨z,(book.enc.2 _ M.laws.infinity.1.1).1,avoid,?_⟩⟩
  · intro j js
    have e : j = z := ((M.laws.pair_spec _ _ _).mp js).elim id id
    exact ⟨_,at_top _ _,e.symm ▸ addr⟩
  · intro i iw
    obtain ⟨t,tw,var,g⟩ := book.variables _ iw
    refine ⟨t,tw,var,?_,fun _ h => g ((gl _ _).mp h).1⟩
    intro x tx
    have e : t = z := (name_read.mp tx).1
    exact avoid i (by change M.atPair Var z i; rw [←e]; exact (var _).mpr rfl)
  intro x
  exact ⟨fun a => a.elim (fun h => (name_read.mp h).2)
    (fun h => (other ((gl _ _).mp h).1).elim),fun e => .inl (name_read.mpr ⟨rfl,e⟩)⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
