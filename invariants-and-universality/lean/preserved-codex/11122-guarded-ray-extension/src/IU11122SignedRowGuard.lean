import IU11122RayEventRows

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e t n x y q p i l r z u δ f : V.obj}

/-- The full signed pool is enough for the validity test. All four
bounded quantifiers run over its actual internal enumeration. -/
theorem obs_signed_pool (sq : ∀ q, V.mem q Q ↔ SignedQ V q)
    (rd : Rays V (V.power Q) δ) : Observed V (V.power Q) δ (SignedCut V) := by
  obtain ⟨Q₀,sq₀,en⟩ := signed_enumeration V
  have eq := V.laws.ext Q₀ Q fun q => (sq₀ q).trans (sq q).symm
  subst Q₀
  have present : InternallyCodedRelation V (fun _ q u => V.mem q u) :=
    fun _ q u => D.atom V q u
  have absent : InternallyCodedRelation V (fun _ q u => ¬ V.mem q u) :=
    fun _ q u => (D.atom V q u).neg
  have hit := obs_some rd.1 en present (V.env Q) (fun q _ => obs_ray rd q)
  have miss := obs_some rd.1 en absent (V.env Q) (fun q _ => obs_not rd.1 (obs_ray rd q))
  have guard : Observed V (V.power Q) δ (PoolCut V Q) :=
    obs_and rd.1 hit (obs_and rd.1 miss (obs_and rd.1 (obs_pool_round rd en) (obs_pool_down rd en)))
  exact obs_congr guard fun _ mu => pool_cut_iff sq ((V.laws.power_spec _ _).mp mu)

/-- Selection is by the actual carrier membership of a graph value. -/
def GuardRayValue (V : ZFCModel.{0}) (U S z x y : V.obj) :=
  ∃ u, V.atPair U x u ∧ (V.mem u S → y = u) ∧ (¬ V.mem u S → y = z)

theorem dGuardRayValue (V : ZFCModel.{0}) (U S z x y : Nat) :
    V.D (fun s => GuardRayValue V (s U) (s S) (s z) (s x) (s y)) := by
  unfold GuardRayValue
  repeat' first | apply D.some | apply D.atPair | apply D.both | apply D.neg |
    apply D.imp | apply D.atom | apply D.equal

theorem guard_ray_graph (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (mz : V.mem z S) (mu : V.Map U X (V.power Q)) :
    ∃ f, V.Map f X S ∧ ∀ x, V.mem x X →
      (SignedCut V (V.app U x) → V.app f x = V.app U x) ∧
      (¬ SignedCut V (V.app U x) → V.app f x = z) := by
  obtain ⟨r,rel⟩ := V.relate X S (push U (push S (V.env z)))
    (fun s => GuardRayValue V (s 2) (s 3) (s 4) (s 0) (s 1))
    (dGuardRayValue V 5 6 7 0 1)
  change V.Rel X S r (GuardRayValue V U S z) at rel
  obtain ⟨f,mf,read⟩ := select rel (by
    intro x mx
    have hit := (mu.2 _ mx).2
    by_cases ok : V.mem (V.app U x) S
    · exact ⟨_,ok,_,hit,fun _ => rfl,fun bad => (bad ok).elim⟩
    exact ⟨_,mz,_,hit,fun good => (ok good).elim,fun _ => rfl⟩)
  refine ⟨f,mf,?_⟩
  intro x mx
  obtain ⟨u,edge,yes,no⟩ := read x mx
  rw [map_at mu edge]
  exact ⟨fun cut => yes ((hs _).mpr cut),fun bad => no (fun m => bad ((hs _).mp m))⟩

theorem guard_ray_meas (sig : Sigma V.toSets X b) (rc : Rays V S c)
    (rd : Rays V (V.power Q) δ) (meas : Meas V.toSets X b (V.power Q) δ U)
    (ok : Observed V X b (fun x => SignedCut V (V.app U x))) (mf : V.Map f X S)
    (rule : ∀ x, V.mem x X → (SignedCut V (V.app U x) → V.app f x = V.app U x) ∧
      (¬ SignedCut V (V.app U x) → V.app f x = z)) :
    Meas V.toSets X b S c f := by
  apply ray_meas sig rc mf
  intro q
  have bit := pull_observed meas (obs_ray rd q)
  have test := obs_or sig (obs_and sig ok bit) (obs_and sig (obs_not sig ok) (obs_const sig (V.mem q z)))
  refine obs_congr test ?_
  intro x mx
  by_cases good : SignedCut V (V.app U x)
  · rw [(rule x mx).1 good]
    exact ⟨fun h => (h.resolve_right (fun k => k.1 good)).2,fun h => .inl ⟨good,h⟩⟩
  rw [(rule x mx).2 good]
  exact ⟨fun h => (h.resolve_left (fun k => good k.1)).2,fun h => .inr ⟨good,h⟩⟩

end
end IU11122
