import IU13BMountCutCodes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace BoundedRead
variable (h : BoundedRead M V μ G B) (r : M.Rel V J I (Seen M Y μ))
include h r

theorem partial_value (e : M.atPair I x y) :
    M.mem x V ∧ M.mem y J ∧ M.app G x = y := by
  obtain ⟨_,_,a,b,d⟩ := r.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) d
  obtain ⟨_,_,u,v⟩ := (r.2 _ _ a b).mp e
  exact ⟨a,b,h.sound u a v⟩

/-- Restricting to values in J still gives a partial solution when J
is transitive, even before a bound on all values is available. -/
theorem partial_closed (t : M.isTrans J) : Approx M μ I := by
  intro x y e
  obtain ⟨xv,yj,_⟩ := h.partial_value r e
  obtain ⟨D,dy,a,f⟩ := (r.2 _ _ xv yj).mp e
  have hit z d (zp : M.atPair μ z x) (v : M.atPair D z d) (w : M.mem d y) : M.atPair I z d :=
    (r.2 _ _ (h.dom _ _ zp) (t _ yj _ w)).mpr ⟨D,dy,a,v⟩
  constructor
  · intro z m
    obtain ⟨d,v,w⟩ := (a _ _ f).1 _ m
    exact ⟨d,hit _ _ m v w,w⟩
  intro d w
  obtain ⟨z,m,v⟩ := (a _ _ f).2 _ w
  exact ⟨z,m,hit _ _ m v w⟩

theorem partial_adjoin (t : M.isTrans J) (xv : M.mem x V)
    (done : ∀ z, M.atPair μ z x → M.atPair I z (M.app G z)) :
    Approx M μ (M.adjoin I (M.ordered x (M.app G x))) := by
  have sub : M.sub I (M.adjoin I (M.ordered x (M.app G x))) :=
    fun _ m => (M.adjoin_iff _ _ _).mpr (.inl m)
  intro a b d
  rcases (M.adjoin_iff _ _ _).mp d with k|k
  · obtain ⟨u,v⟩ := h.partial_closed r t a b k
    constructor
    · intro z w
      obtain ⟨c,m,t'⟩ := u _ w
      exact ⟨c,sub _ m,t'⟩
    intro c t'
    obtain ⟨z,w,m⟩ := v _ t'
    exact ⟨z,w,sub _ m⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
  exact ⟨fun z za => ⟨_,sub _ (done z za),(h.law _ xv _).mpr ⟨z,za,rfl⟩⟩,by
    intro c t'
    obtain ⟨z,w,rfl⟩ := (h.law _ xv _).mp t'
    exact ⟨z,w,sub _ (done z w)⟩⟩
end BoundedRead
end IU13B1.Neeman
