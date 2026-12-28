import IU13BTailBinder

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))


theorem slot_iff (p : V.obj) (x y : (s₀.world g).obj) :
    let e := checkInclusion s₀.site (s₀.before g)
    Slot (s₀.world g) (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R)
        (e.j p) ((s₀.world g).ordered x y) ↔
      V.mem p R ∧ ∃ v b d, V.atPair p a v ∧ (s₀.before g).name v = (s₀.world g).ordered b d ∧
        (s₀.world g).atPair b x y := by
  intro e
  obtain ⟨H,t,i⟩ := ground_transitive_cover V R
  constructor
  · rintro ⟨h,v,b,d,j,l,k⟩
    have u := (e.mem _ _).mp h
    obtain ⟨v,_,rfl⟩ := (e.members _ _).mp (Fragment.components (trans_image e t)
      (by exact (trans_image e t) _ ((e.mem _ _).mpr (t _ i _ u)) _ j)).2
    exact ⟨u,v,b,d,(e.graph _ _ _).mp j,(interpret_name s₀.site (s₀.before g) v).symm.trans l,k⟩
  rintro ⟨u,v,b,d,j,l,k⟩
  exact ⟨(e.mem _ _).mpr u,_,b,d,(e.graph _ _ _).mpr j,(interpret_name s₀.site (s₀.before g) v).trans l,k⟩

end IU13B1.Tail
