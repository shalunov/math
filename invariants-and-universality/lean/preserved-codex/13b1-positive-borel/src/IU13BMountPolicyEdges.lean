import IU13BMountPolicyTurns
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
variable {H₀ D₀ : M.obj} (q : Board M H₀ I Z Clock D₀ R₀ E raw P T J)
include q

theorem Board.first (hh : M.mem h H₀) (yp : M.mem y P) :
    M.atPair J (M.ordered M.empty h) y ↔
      ∃ a, y = M.ordered M.one (M.ordered h a) ∧ M.atPair R₀ h a := by
  rw [q.edges.2 _ _ (q.history hh).1 yp]
  constructor
  · rintro (⟨h',m,k,e,rfl,eq,ha⟩|⟨k,z,e,_⟩|⟨z,i,u,h',e,_⟩)
    · obtain ⟨_,rfl⟩ := ordered_inj (M := M) e
      exact ⟨_,eq,ha⟩
    · exact ((tags M).1 (ordered_inj (M := M) e).1).elim
    exact ((tags M).2.1 (ordered_inj (M := M) e).1).elim
  rintro ⟨a,rfl,ha⟩
  exact .inl ⟨_,_,_,rfl,rfl,rfl,ha⟩

theorem Board.second (hi : M.mem i I) (yp : M.mem y P) :
    M.atPair J (M.ordered M.one i) y ↔
      ∃ z, y = M.ordered M.two z ∧ M.atPair E i z := by
  rw [q.edges.2 _ _ (q.answer hi).1 yp]
  constructor
  · rintro (⟨h',m,k,e,_⟩|⟨k,z,e,eq,iz⟩|⟨z,i,u,h',e,_⟩)
    · exact ((tags M).1 (ordered_inj (M := M) e).1.symm).elim
    · obtain ⟨_,rfl⟩ := ordered_inj (M := M) e
      exact ⟨_,eq,iz⟩
    exact ((tags M).2.2 (ordered_inj (M := M) e).1).elim
  rintro ⟨z,rfl,iz⟩
  exact .inr (.inl ⟨_,_,rfl,rfl,iz⟩)

theorem Board.third (zz : M.mem z Z) (yp : M.mem y P) :
    M.atPair J (M.ordered M.two z) y ↔
      ∃ i h, y = M.ordered M.empty h ∧ M.atPair raw (M.ordered z i) h := by
  rw [q.edges.2 _ _ (q.post zz) yp]
  constructor
  · rintro (⟨h',m,k,e,_⟩|⟨k,z,e,_⟩|⟨z',i,u,h',e,rfl,eq,r⟩)
    · exact ((tags M).2.1 (ordered_inj (M := M) e).1.symm).elim
    · exact ((tags M).2.2 (ordered_inj (M := M) e).1.symm).elim
    obtain ⟨_,rfl⟩ := ordered_inj (M := M) e
    exact ⟨_,_,eq,r⟩
  rintro ⟨i,h,rfl,r⟩
  exact .inr (.inr ⟨_,_,_,_,rfl,rfl,rfl,r⟩)

end Policies
end Arena
end IU13B1.Neeman
