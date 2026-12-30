import IU13BMountPolicyAppearance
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
variable {K₀ O₀ : M.obj}
variable (q : Scheme M b d₀ Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g)
include q

open IU13B1.RankClock
theorem Scheme.moves_bounded (inc : Inaccessible M δ) (lev : levels M δ W)
    (sub : M.sub b.types (M.app W δ)) :
    M.sub d₀.Moves (M.app W δ) := by
  intro y ym
  obtain ⟨l,k,t,u,rfl,lw,kw,tm,ut⟩ := (q.mount.moves _).mp ym
  have omega := Rule5.rank_omega_mem inc lev
  have tr := lev.trans inc.1.1 (at_top _ _)
  have td := Rule5.rank_map_mem inc lev (tr _ omega _ kw) omega tm
  have pair {x y : M.obj} := Rule5.rank_limit_closed_ordered (x := x) (y := y) lev inc.1.1 (Rule5.inaccessible_no_last_rank inc)
  exact pair (tr _ omega _ lw) (pair td (sub _ ut))

theorem Scheme.root_legal
    (bx : b.X = M.two) (hh : M.mem h d₀.H)
    (ut : M.mem u b.types) (ar : M.atPair b.arity u M.two)
    (el : M.mem u b.elastic) (rt : M.mem u b.root)
    (node : b.node u M.empty M.empty) (dm : M.atPair b.domain u κ)
    (large : (M.app d₀.Length h = M.empty ∧ M.mem rankX κ) ∨
      (M.app d₀.Length h ≠ M.empty ∧ ∃ d, M.atPair b.domain (M.app d₀.Prev h) d ∧ M.mem d κ)) :
    M.atPair d₀.A h (IITriple M M.empty M.empty u) := by
  let r : GStarRound M := ⟨M.app d₀.Length h,M.empty,M.empty,M.empty,u,u,M.empty,M.empty⟩
  have z := M.laws.infinity.1.1
  have x : M.mem M.empty b.X := bx.symm ▸ (IU11121.Forcing.two_iff M.laws _).mpr (.inl rfl)
  exact (q.register r hh rfl z ⟨(q.mount.len.2 _ hh).1,z,Calculus.empty_map M _,ut,ar,el,
    (q.mount.reads _ hh).2.2.2.1,Calculus.empty_map M _,fun i ie => (M.laws.empty_spec i ie).elim,
    node,⟨κ,dm,large⟩,.inl ⟨rfl,rt⟩⟩ ut x).2

end Policies
end Arena
end IU13B1.Neeman
