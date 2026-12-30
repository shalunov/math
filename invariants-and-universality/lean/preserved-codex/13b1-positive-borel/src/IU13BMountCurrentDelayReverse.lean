import IU13BMountCurrentDelayDown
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

theorem Delay.remove (d : Delay M D S Γ Z) (offset : Offset M D)
    (shift : Follows M D p q) (play : Through M Γ Z p t f) :
    Through M Γ S q t f := by
  refine ⟨shift.2.1,play.2.1,play.2.2.1,?_⟩
  intro j jw
  obtain ⟨k,kw,jk,dk⟩ := later jw (offset.1.2 _ jw).1
  obtain ⟨s,b,u,sm,sp,bm,bt,um,uf,live⟩ := play.2.2.2 _ kw
  obtain ⟨k₀,_,r,_,_,tests⟩ := d.read.mp live
  have kk : M.sub k k₀ := fun _ h => (pair_domain r (sm.2 _ h).2).1
  have sub : M.sub j k := fun _ h => M.omega_ord.2.1 _ kw _ jk _ h
  obtain ⟨s₁,sm₁,sq⟩ := actual_typed_raw_prefix shift.2.1 jw
  obtain ⟨b₁,bm₁,bt₁⟩ := actual_typed_raw_prefix play.2.1 jw
  obtain ⟨u₁,um₁,uf₁⟩ := actual_typed_raw_prefix play.2.2.1 jw
  have eq : Agrees M D s s₁ j := by
    intro i a y ij ia iy
    have iw := M.omega_ord.1 _ jw _ ij
    have ak := M.omega_ord.2.1 _ kw _ dk _ (offset.2 _ _ iw jw ij)
    rw [← map_at offset.1 ia,← map_at shift.2.1 (sq _ iy),←shift.2.2 _ iw,
      map_at shift.1 (sp _ (sm.2 _ ak).2)]
    exact (sm.2 _ ak).2
  obtain ⟨_,_,rfl,rfl,hit⟩ := tests _ _ (kk _ jk) (offset.1.2 _ jw).2 (kk _ dk) _ _ _
    sm₁ eq bm₁ (nested_typed_raw_prefix play.2.1 bm₁ bm bt₁ bt sub)
    um₁ (nested_typed_raw_prefix play.2.2.1 um₁ um uf₁ uf sub)
  exact ⟨_,_,_,sm₁,sq,bm₁,bt₁,um₁,uf₁,hit⟩

theorem Board.delay_play (b : Board M Clock Γ π κ C S) (d : Delay M D S Γ Z)
    (offset : Offset M D) (shift : Follows M D p q) (read : Read M Clock q l r) :
    (GameTreeProjects M π κ C l r ↔ ∃ f, Every M Γ Z p f) ∧
    ∀ t, M.Map t M.omega M.omega → (GameTreeProjects M π κ C l r ↔ ∃ f, Through M Γ Z p t f) := by
  obtain ⟨_,_,_,laws⟩ := b
  obtain ⟨u,v⟩ := laws _ _ _ read
  have pos (h : GameTreeProjects M π κ C l r) := (u.mp h).imp fun _ a => d.insert offset shift a
  refine ⟨⟨pos,?_⟩,?_⟩
  · rintro ⟨f,h⟩
    obtain ⟨t,tm,_⟩ := M.refl_bound M.omega
    exact (v t tm).mpr ⟨_,d.remove offset shift (h.through shift.1 tm)⟩
  intro t tm
  exact ⟨fun h => (pos h).imp fun _ a => a.through shift.1 tm,
    fun ⟨_,b⟩ => (v _ tm).mpr ⟨_,d.remove offset shift b⟩⟩
end Current
end Arena
end IU13B1.Neeman
