import IU13BMountPolicyLabelRank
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

theorem one_letter (d : Current.Delay M D T Γ S)
    (hit : M.mem (M.ordered (M.ordered s t) V) S)
    (vm : M.Map V M.one Γ) (vg : M.mem y Γ) :
    ∃ v, M.atPair v M.empty y ∧ M.mem (M.ordered (M.ordered s t) v) S := by
  obtain ⟨v,m,_,value⟩ := levy_extend_domain (Calculus.empty_map M Γ)
    (show M.sub M.empty M.one from fun _ h => (M.laws.empty_spec _ h).elim) vg
  refine ⟨v,value _ (at_top _ _) (not_self _ _),d.read.mpr ?_⟩
  obtain ⟨j,jw,sm,tm,fm,tests⟩ := d.read.mp hit
  have e : j = M.one := by
    apply M.laws.ext
    intro i
    constructor
    · intro ij
      obtain ⟨w,wi,e⟩ := vm.1 _ (fm.2 i ij).2
      exact (ordered_inj (M := M) e).1.symm ▸ wi
    intro io
    obtain ⟨w,wi,e⟩ := fm.1 _ (vm.2 i io).2
    exact (ordered_inj (M := M) e).1.symm ▸ wi
  subst j
  refine ⟨_,jw,sm,tm,m,?_⟩
  intro j n jo a b p r f pm ag rm sb ff _
  apply tests _ _ jo a b _ _ _ pm ag rm sb ff
  have z := ((M.mem_succ _ _).mp jo).resolve_left (M.laws.empty_spec j)
  intro x xf
  obtain ⟨i,ij,_⟩ := ff.1 _ xf
  exact (M.laws.empty_spec i (z ▸ ij)).elim

end Policies
end Arena
end IU13B1.Neeman
