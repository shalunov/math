import IU13BMountCurrentStep
import IU13BMountCurrentPayoffs
import IU13BMountIssuerTables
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
variable {X V O J μ I E G c h₀ T₀ p₀ s' t' u' k' m' g' : M.obj}
open IU13B2.Dyadic.InternalTree

/-- A set of copied nodes. There is no requirement that the assigned
lengths be consecutive, or that a point of the path be chosen externally. -/
def At (M : ZFCModel.{0}) (X s t u : M.obj) :=
  M.mem (M.ordered (M.ordered s t) u) X

structure Chain (M : ZFCModel.{0}) (X p Γ Z : M.obj) : Prop where
  first : ∃ s t u, At M X s t u
  view : ∀ s t u, At M X s t u → At M Z s t u ∧ M.sub s p ∧
    ∃ k, M.mem k M.omega ∧ M.Map s k M.two ∧ M.Map t k M.omega ∧ M.Map u k Γ
  compare : ∀ s t u s' t' u', At M X s t u → At M X s' t' u' →
    (M.sub t t' ∧ M.sub u u') ∨ (M.sub t' t ∧ M.sub u' u)
  grow : ∀ s t u, At M X s t u → ∃ a b c, At M X a b c ∧ M.sub t b ∧ ¬M.sub b t

theorem map_width (h : M.Map s n A) (h' : M.Map t k B)
    (sub : M.sub s t) : M.sub n k :=
  fun _ i => (pair_domain h' (sub _ (h.2 _ i).2)).1

theorem longer (x : Chain M X p Γ Z)
    (h : At M X s t u) (m : M.Map t k M.omega) (w : M.mem k M.omega) :
    ∃ a b c, At M X a b c ∧ ∃ y, M.atPair b k y := by
  obtain ⟨a,b,c,abc,tb,bt⟩ := x.grow _ _ _ h
  obtain ⟨_,_,n,nw,_,nm,_⟩ := x.view _ _ _ abc
  suffices kn : M.mem k n from ⟨a,b,c,abc,_,(nm.2 _ kn).2⟩
  have bad (nk : M.sub n k) : False := by
    apply bt
    intro z zb
    obtain ⟨i,in',rfl⟩ := nm.1 _ zb
    have e := m.2 _ (nk _ in')
    rw [map_at nm (tb _ e.2)]
    exact e.2
  rcases M.omega_ord.2.2 _ _ w nw with e|e|e
  · exact (bad (fun _ h => e.symm ▸ h)).elim
  · exact e
  exact (bad (M.omega_ord.2.1 _ w _ e)).elim

end Current
end Arena
end IU13B1.Neeman
