import IU13BMountPolicySafeMaps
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

def Half (M : ZFCModel.{0}) (Clock n : M.obj) :=
  ∃ i, M.atPair Clock i n

/-- Ground data which persist under inclusion. The stored invariant uses
the exact policy tables, before a collapse or a choice of II triples. -/
structure Stable (M : ZFCModel.{0})
    (Clock H N L Y I Z O raw A typ act start : M.obj) : Prop where
  clock : GStarBinaryClock M Clock
  inside : M.sub N H
  root : M.mem start N
  len : M.Map L H M.omega
  zero : M.app L start = M.empty
  keys : M.Product H Y I
  posts : M.Map typ I Z
  actions : M.Map act Z M.two
  inputs : M.Product Z M.two O
  advance : M.Map raw O H
  next : ∀ h y, M.mem h N → M.mem y Y → M.atPair A h y →
    let z := M.app typ (M.ordered h y)
    ∀ x, M.mem x M.two → (Half M Clock (M.app L h) → x = M.app act z) →
      let h' := M.app raw (M.ordered z x)
      M.mem h' N ∧ M.app L h' = M.succ (M.app L h)

theorem on_clock (c : GStarBinaryClock M Clock) (kw : M.mem k M.omega) :
    Half M Clock (M.app Clock k) ∧ ¬ Half M Clock (M.succ (M.app Clock k)) := by
  refine ⟨⟨_,(c.1.2 _ kw).2⟩,?_⟩
  rintro ⟨i,e⟩
  exact c.slots_distinct.2 _ _ (pair_domain c.1 e).1 kw (map_at c.1 e)

end Policies
end Arena
end IU13B1.Neeman
