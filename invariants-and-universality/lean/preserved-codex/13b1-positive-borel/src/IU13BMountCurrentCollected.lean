import IU13BMountCurrentNested
import IU13BMountCurrentInside
import IU13BMountCurrentOdd
import IU13BMountCurrentJoined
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
variable (w₀ : Walk M L O J F Q π P C V)
include w₀
variable (rows : OddRows M L O J I W G T₀ p₀)
include rows

/-- Collect the image of the odd labels in the target using Separation,
then use ordinary Foundation there to exclude an all-even path. -/
theorem Walk.collect (ty : M.isTrans Q) (ev : EvenDrop M L O J I R)
    (typed : Shaped M Γ (M.app π T₀)) : ∃ X, Chain M X (M.app π p₀) Γ (M.app π T₀) := by
  obtain ⟨X,read⟩ := w₀.rows_inside rows ty
  refine ⟨X,?_,?_,?_,?_⟩
  · obtain ⟨i,iw,ip⟩ := w₀.odd ev
    obtain ⟨_,s,t,u,_,_,_,eq,_⟩ := w₀.row rows ty iw ip
    exact ⟨_,_,_,(read _).mpr ⟨_,iw,ip,eq⟩⟩
  · intro s t u h
    obtain ⟨i,iw,ip,e⟩ := (read _).mp h
    obtain ⟨_,a,b,c,_,_,_,eq,hit,sub⟩ := w₀.row rows ty iw ip
    obtain ⟨a',rfl⟩ := ordered_inj (M := M) (eq.symm.trans e)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) a'
    exact ⟨hit,sub,typed _ _ _ hit⟩
  · intro s t u s' t' u' h h'
    obtain ⟨i,iw,ip,e⟩ := (read _).mp h
    obtain ⟨j,jw,jp,e'⟩ := (read _).mp h'
    rcases M.omega_ord.2.2 _ _ iw jw with rfl|lt|lt
    · obtain ⟨a',rfl⟩ := ordered_inj (M := M) (e.symm.trans e')
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) a'
      exact .inl ⟨fun _ h => h,fun _ h => h⟩
    · obtain ⟨a,_,b⟩ := w₀.nested rows ty iw ip jw jp lt e e'
      exact .inl ⟨a,b⟩
    obtain ⟨a,_,b⟩ := w₀.nested rows ty jw jp iw ip lt e' e
    exact .inr ⟨a,b⟩
  intro s t u h
  obtain ⟨i,iw,ip,e⟩ := (read _).mp h
  have jw := M.laws.infinity.1.2 _ iw
  have jp := rows.next _ _ ip (w₀.legal _ _ jw (at_top _ _))
  obtain ⟨_,a,b,c,_,_,_,e',_⟩ := w₀.row rows ty jw jp
  obtain ⟨sub,proper,_⟩ := w₀.nested rows ty iw ip jw jp (at_top _ _) e e'
  exact ⟨_,_,_,(read _).mpr ⟨_,jw,jp,e'⟩,sub,proper⟩

end Current
end Arena
end IU13B1.Neeman
