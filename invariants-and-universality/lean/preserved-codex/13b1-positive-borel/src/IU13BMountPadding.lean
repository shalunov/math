import IU13BMountBinaryClock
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
open IU13B1.RankClock IU13B1.RankClock.Rule5
variable {Clock K Tree θ Tower νL Pool Par Subtype High Cap : M.obj}

theorem padded (M : ZFCModel.{0}) (T K : M.obj) :
    ∃ Tree, ∀ p, M.mem p Tree ↔ HistoryMark.VacuousNode M T K p := by
  obtain ⟨P,p⟩ := M.cartesian M.omega M.omega
  obtain ⟨B,b⟩ := M.cartesian M.omega (M.power P)
  obtain ⟨D,d⟩ := M.cartesian T B
  obtain ⟨Tree,t⟩ := M.cut D (push T (push K (M.env M.omega)))
    (fun s => ∃ v n a q, s 0 = M.ordered v q ∧ q = M.ordered n a ∧
      M.mem v (s 1) ∧ M.mem n (s 3) ∧ M.atPair (s 2) v n ∧ M.Map a n (s 3))
    (by sets16410)
  refine ⟨Tree,fun x => (t _).trans ?_⟩
  constructor
  · rintro ⟨_,v,n,a,q,eq,e,vt,nw,vn,m⟩
    exact ⟨v,n,a,eq.trans (congrArg (M.ordered v) e),vt,nw,vn,m⟩
  rintro ⟨v,n,a,rfl,vt,nw,vn,m⟩
  have sub : M.sub a P := by
    intro u h
    obtain ⟨j,jn,rfl⟩ := m.1 _ h
    exact (p _).mpr ⟨_,_,M.omega_ord.1 _ nw _ jn,(m.2 _ jn).1,rfl⟩
  have nb := (b (M.ordered n a)).mpr ⟨_,_,nw,(M.laws.power_spec _ _).mpr sub,rfl⟩
  exact ⟨(d _).mpr ⟨_,_,vt,nb,rfl⟩,v,n,a,_,rfl,rfl,vt,nw,vn,m⟩

end Arena
end IU13B1.Neeman
