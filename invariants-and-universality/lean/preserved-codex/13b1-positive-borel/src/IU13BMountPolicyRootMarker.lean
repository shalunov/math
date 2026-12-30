import IU13BMountPolicyReadHeight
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

open IU13B1.RankClock
variable {α β ν η θ σ d₁ d₂ ρ U₁ U₂ args oldArgs newArgs perm arity dom rank rel exceeds : M.obj}

abbrev blank (M : ZFCModel.{0}) := M.ordered (M.ordered M.empty M.empty) M.empty

theorem no_transitive_blank (e : M.mem i (blank M)) (tr : M.isTrans i) : False := by
  let a := M.ordered M.empty M.empty
  let b := M.pair M.empty M.empty
  have ab : M.mem b a := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have eb : M.mem M.empty b := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have bt : M.isTrans b := by
    intro y yb z zy
    have yz : y = M.empty := ((M.laws.pair_spec _ _ _).mp yb).elim id id
    exact (M.laws.empty_spec z (yz ▸ zy)).elim
  have ba : b ≠ a := fun h => pair_not_transitive _ _ (h ▸ bt)
  rcases (M.laws.pair_spec _ _ _).mp e with eq|eq
  · rw [eq] at tr
    have m := tr _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)) _ ab
    exact ba (((M.laws.pair_spec _ _ _).mp m).elim id id)
  rw [eq] at tr
  have m := tr _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)) _ ab
  exact M.laws.empty_spec _ (((M.laws.pair_spec _ _ _).mp m).resolve_left ba ▸ eb)

theorem no_indexed_blank (iw : M.mem i M.omega) : ¬ M.mem (blank M) (M.ordered i y) := by
  intro h
  apply no_transitive_blank (M := M) (i := i) _ (M.omega_ord.2.1 _ iw)
  rcases (M.laws.pair_spec _ _ _).mp h with e|e <;> rw [e] <;>
    exact (M.laws.pair_spec _ _ _).mpr (.inl rfl)

theorem blank_test (gm : M.Map g M.omega U) :
    Current.NodeAt M M.empty M.empty M.empty g ↔ M.mem (blank M) (M.app g M.empty) := by
  constructor
  · rintro ⟨x,v,gx,eq,node⟩
    have vz : v = M.empty := M.laws.ext _ _ fun z => ⟨fun h => by
      obtain ⟨i,iz,_⟩ := (eq _).mp h
      exact (M.laws.empty_spec _ iz).elim,fun h => (M.laws.empty_spec _ h).elim⟩
    rw [map_at gm gx]
    rw [vz] at node
    exact node
  intro h
  exact ⟨_,_,(gm.2 _ M.laws.infinity.1.1).2,fun z =>
    ⟨fun h => (M.laws.empty_spec z h).elim,fun ⟨i,iz,_⟩ => (M.laws.empty_spec i iz).elim⟩,h⟩

end Policies
end Arena
end IU13B1.Neeman
