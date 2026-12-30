import IU13BMountPolicyRegions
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
variable {K₀ f₀ g₀ : M.obj} (ρ : Regions M P T J G K F A f S B g)
include ρ

theorem Regions.open_answer (xg : M.mem x G) (xt : M.mem x T) :
    M.mem (M.app f x) G ∧ M.atPair J x (M.app f x) ∧ M.mem (M.app F (M.app f x)) (M.app F x) :=
  let h := (ρ.openDomain x).mpr ⟨xg,xt⟩
  ⟨(ρ.openMap.2 _ h).1,ρ.openMove _ h⟩

theorem Regions.open_other (xg : M.mem x G) (xt : ¬M.mem x T) (yp : M.mem y P)
    (xy : M.atPair J x y) :
    M.mem y G ∧ M.mem (M.app F y) (M.app F x) := by
  have m := ρ.ranked.2.2.1.map
  rcases ρ.ranked.2.2.2 _ _ (m.2 _ xg).2 with h|h|h
  · exact (M.laws.empty_spec _ h).elim
  · exact (xt h.1).elim
  obtain ⟨yg,_,_,e,lt⟩ := h.2 _ yp xy
  exact ⟨yg,by rw [map_at m e];exact lt⟩

theorem Regions.safe_other (xs : M.mem x S) (xt : M.mem x T) (yp : M.mem y P)
    (xy : M.atPair J x y) : M.mem y S := by
  obtain ⟨xp,xg⟩ := (ρ.safe _).mp xs
  exact (ρ.safe _).mpr ⟨yp,fun yg => xg (ρ.exactG.2.2 _ xp (.inl ⟨xt,y,yg,xy⟩))⟩

theorem Regions.safe_answer (xs : M.mem x S) (xt : ¬ M.mem x T) :
    M.mem (M.app g x) S ∧ M.atPair J x (M.app g x) :=
  let h := (ρ.closedDomain _).mpr ⟨xs,xt⟩
  ⟨(ρ.closedMap.2 _ h).1,ρ.closedMove _ h⟩

theorem Regions.no_infinite (m : M.Map u M.omega P) (s : M.mem (M.app u M.empty) G)
    (legal : ∀ i, M.mem i M.omega → M.atPair J (M.app u i) (M.app u (M.succ i)))
    (moves : ∀ i, M.mem i M.omega → M.mem (M.app u i) T →
      M.app u (M.succ i) = M.app f (M.app u i)) : False := by
  obtain ⟨_,_,a⟩ := every_reach_policy_run_hits ρ.ranked
    (fun x => (ρ.openDomain x).trans (and_congr_right fun _ => (and_iff_left (M.laws.empty_spec _)).symm))
    ρ.openMap (fun x h => (ρ.openMove x h).2) m s legal (fun i iw h =>
      moves _ iw ((ρ.openDomain _).mp h).2)
  exact M.laws.empty_spec _ a

theorem Regions.safe_invariant (m : M.Map u M.omega P) (s : M.mem (M.app u M.empty) S)
    (legal : ∀ i, M.mem i M.omega → M.atPair J (M.app u i) (M.app u (M.succ i)))
    (moves : ∀ i, M.mem i M.omega → ¬ M.mem (M.app u i) T →
      M.app u (M.succ i) = M.app g (M.app u i)) :
    ∀ i, M.mem i M.omega → M.mem (M.app u i) S := by
  have h : ∀ i, M.mem i M.omega → ∀ x, M.atPair u i x → M.mem x S := by
    refine M.induct (push u (M.env S)) (fun q => ∀ x, M.atPair (q 1) (q 0) x → M.mem x (q 2))
      (by sets16410) ?_ ?_
    · exact fun _ p => map_at m p ▸ s
    intro i iw ih x ix
    have old : M.mem (M.app u i) S := ih _ (m.2 _ iw).2
    change M.atPair u (M.succ i) x at ix
    rw [←map_at m ix]
    by_cases t : M.mem (M.app u i) T
    · exact ρ.safe_other old t (m.2 _ (M.laws.infinity.1.2 _ iw)).1 (legal i iw)
    rw [moves _ iw t]
    exact (ρ.safe_answer old t).1
  exact fun _ iw => h _ iw _ (m.2 _ iw).2

end Policies
end Arena
end IU13B1.Neeman
