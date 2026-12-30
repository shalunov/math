import IU13BMountCurrentDelay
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
variable {E : ZFCModel.{0}} (ι : Inclusion M E)


theorem offset_check (o : Offset M D) : Offset E (ι.j D) := by
  refine ⟨ι.natural ▸ lift_map ι o.1,?_⟩
  intro i j iw jw ij
  obtain ⟨a,aw,rfl⟩ := nat_down ι iw
  obtain ⟨b,bw,rfl⟩ := nat_down ι jw
  rw [lift_app ι o.1 aw,lift_app ι o.1 bw,ι.mem]
  exact o.2 _ _ aw bw ((ι.mem _ _).mp ij)

theorem agrees_check (o : Offset M D) (jw : M.mem j M.omega) (qm : M.Map q j M.two) :
    Agrees E (ι.j D) (ι.j s) (ι.j q) (ι.j j) ↔ Agrees M D s q j := by
  constructor
  · intro a i u b ij iu ib
    exact (ι.graph _ _ _).mp (a _ _ _ ((ι.mem _ _).mpr ij) ((ι.graph _ _ _).mpr iu)
      ((ι.graph _ _ _).mpr ib))
  intro h i u b ij iu ib
  obtain ⟨r,rj,rfl⟩ := (ι.members _ _).mp ij
  have rw := M.omega_ord.1 _ jw _ rj
  rw [← map_at (lift_map ι o.1) iu,← map_at (lift_map ι qm) ib,
    lift_app ι o.1 rw,lift_app ι qm rj,ι.graph]
  exact h _ _ _ rj (o.1.2 _ rw).2 (qm.2 _ rj).2

theorem tests_check (o : Offset M D) (kw : M.mem k M.omega) :
    Tests E (ι.j D) (ι.j S) E.omega E.two (ι.j Γ) (ι.j k) (ι.j s) (ι.j t) (ι.j f) ↔
      Tests M D S M.omega M.two Γ k s t f := by
  rw [← two_check ι,← ι.natural]
  constructor
  · intro a j m jk jm mk q b v qm eq bm bt vm vf
    obtain ⟨_,_,rfl,rfl,l⟩ := a _ _ ((ι.mem _ _).mpr jk) ((ι.graph _ _ _).mpr jm)
      ((ι.mem _ _).mpr mk) _ _ _ (lift_map ι qm)
      ((agrees_check ι o (M.omega_ord.1 _ kw _ jk) qm).mpr eq) (lift_map ι bm)
      (sub_image ι bt) (lift_map ι vm) (sub_image ι vf)
    rw [←ι.ordered,←ι.ordered,ι.mem] at l
    exact ⟨_,_,rfl,rfl,l⟩
  intro a j m jk jm mk q b v qm eq bm bt vm vf
  obtain ⟨i,ik,rfl⟩ := (ι.members _ _).mp jk
  obtain ⟨r,rk,rfl⟩ := (ι.members _ _).mp mk
  have iw := M.omega_ord.1 _ kw _ ik
  obtain ⟨q',x,rfl⟩ := inclusion_finite_map_old ι iw qm
  obtain ⟨b',y,rfl⟩ := inclusion_finite_map_old ι iw bm
  obtain ⟨v',z,rfl⟩ := inclusion_finite_map_old ι iw vm
  obtain ⟨_,_,rfl,rfl,l⟩ := a _ _ ik ((ι.graph _ _ _).mp jm) rk _ _ _ x
    ((agrees_check ι o iw x).mp eq) y (sub_back ι bt) z (sub_back ι vf)
  exact ⟨_,_,rfl,rfl,by rwa [← ι.ordered,← ι.ordered,ι.mem]⟩
end Current
end Arena
end IU13B1.Neeman
