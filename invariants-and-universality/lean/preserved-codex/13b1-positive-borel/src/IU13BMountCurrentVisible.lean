import IU13BMountCurrentBoard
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
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

open Rule5
theorem names_below (inc : Inaccessible M δ) (lev : levels M δ W) (kw : M.mem k M.omega)
    (sm : M.Map s k M.two) (tm : M.Map t k M.omega) :
    ∃ ζ, M.mem ζ δ ∧ ∀ τ, M.mem ζ τ → M.mem τ δ →
      M.mem s (M.app W τ) ∧ M.mem t (M.app W τ) ∧ M.mem (M.ordered s t) (M.app W τ) := by
  have omega := Rule5.rank_omega_mem inc lev
  have tr := lev.trans inc.1.1 (at_top _ _)
  have z := M.laws.infinity.1.1
  have one := M.laws.infinity.1.2 _ z
  have two := M.laws.infinity.1.2 _ one
  have kd := tr _ omega _ kw
  have sd := Rule5.rank_map_mem inc lev kd (tr _ omega _ two) sm
  have td := Rule5.rank_map_mem inc lev kd omega tm
  have u := Rule5.rank_limit_closed_ordered lev inc.1.1 (Rule5.inaccessible_no_last_rank inc) sd td
  obtain ⟨ζ,zd,sub⟩ := (lev.2 _ (at_top _ _) _).mp u
  refine ⟨ζ,zd,?_⟩
  intro τ zτ τd
  have x := (lev.2 _ (below_top τd) _).mpr ⟨ζ,zτ,sub⟩
  have p := fields (lev.trans inc.1.1 (below_top τd)) x
  exact ⟨p.1,p.2,x⟩

theorem Every.assign (b : Every M Γ S p f) (tr : M.isTrans U) (su : M.mem S U)
    (bu : M.mem β U) (kw : M.mem k M.omega)
    (sm : M.Map s k M.two) (ss : M.sub s p) (tm : M.Map t k M.omega) :
    ∃ u h, M.Map u k Γ ∧ M.sub u f ∧ M.mem u U ∧
      (∀ j, M.mem j k → M.mem (M.ordered j (M.app u j)) U) ∧
      M.Map h M.omega U ∧ NativeRule6Tuple M S u k β h ∧ NodeAt M k s t h ∧
      (∀ z, M.mem z u ↔ ∃ j, M.mem j k ∧ M.atPair h (M.succ j) z) := by
  obtain ⟨u,um,uf⟩ := actual_typed_raw_prefix b.1 kw
  have hit := b.2 k s t u kw sm ss tm um uf
  have uu := (fields tr (tr _ su _ hit)).2
  have pair j (hi : M.mem j k) := tr _ uu _ (um.2 _ hi).2
  obtain ⟨h,hm,tu,_⟩ := native_rule6_assignment_with_padding kw um (fun _ h => h) su pair bu su
  exact ⟨u,h,um,uf,uu,pair,hm,tu,(node_iff um hm tu).mpr hit,slot_set um hm tu⟩
end Current
end Arena
end IU13B1.Neeman
