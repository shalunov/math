import IU13BMountPolicyPrevious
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

omit q in
structure Measure (M : ZFCModel.{0}) (b : GStarAtoms M) (Y δ D : M.obj) : Prop where
  dom : M.Map b.domain b.types δ
  tab : M.Map D Y δ
  read : ∀ l t u, M.mem (IITriple M l t u) Y → M.app D (IITriple M l t u) = M.app b.domain u

theorem Scheme.measure (dm : M.Map b.domain b.types δ) :
    ∃ D, Measure M b d₀.Moves δ D := by
  obtain ⟨R,r⟩ := M.relate d₀.Moves δ (M.env b.domain)
    (fun s => ∃ l t u z, z = M.ordered t u ∧ s 0 = M.ordered l z ∧ M.atPair (s 2) u (s 1))
    (by sets16410)
  change M.Rel d₀.Moves δ R (fun y d => ∃ l t u z, z = M.ordered t u ∧
    y = M.ordered l z ∧ M.atPair b.domain u d) at r
  obtain ⟨D,m,w⟩ := select r fun y ym => by
    obtain ⟨l,_,t,u,rfl,_,_,_,ut⟩ := (q.mount.moves _).mp ym
    exact ⟨_,(dm.2 _ ut).1,_,_,_,_,rfl,rfl,(dm.2 _ ut).2⟩
  refine ⟨D,dm,m,?_⟩
  intro l t u ym
  obtain ⟨_,_,_,_,rfl,e,d⟩ := w _ ym
  obtain ⟨_,e'⟩ := ordered_inj (M := M) e
  obtain ⟨_,rfl⟩ := ordered_inj (M := M) e'
  exact (map_at dm d).symm

theorem Scheme.larger_domain (a₀ : Measure M b d₀.Moves δ D)
    (move : M.atPair d₀.A h y) (pos : M.app d₀.Length h ≠ M.empty) :
    M.mem (M.app b.domain (M.app d₀.Prev h)) (M.app D y) := by
  obtain ⟨hh,yy,_⟩ := q.key move
  obtain ⟨r,_,rn,eq,leg⟩ := (q.mount.rows _ hh _ yy).mp move
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨d,du,first|⟨_,u,u0,lt⟩⟩,_⟩ := leg
  · exact (pos (rn.symm.trans first.1)).elim
  rw [eq] at yy ⊢
  rw [a₀.read _ _ _ yy,map_at a₀.dom du,map_at a₀.dom u0]
  exact lt

end Policies
end Arena
end IU13B1.Neeman
