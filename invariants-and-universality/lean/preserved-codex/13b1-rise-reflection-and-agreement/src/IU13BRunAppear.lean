import RiseEarlier
import IU13BBankStationary

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


theorem appearance_mono (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (r : CutsAt V P R) (t : V.Product V.omega P Y) (a₀ : V.mem a V.omegaTwo)
    (b₀ : V.mem b a) {x : (extension M g).obj} (m : OldBy M g Y R b x) : OldBy M g Y R a x := by
  have w : Visible (checkInclusion M g) (filterObj M g) G := filter_mem M g
  obtain ⟨Q,c⟩ := cut_exists V P b
  obtain ⟨S,d⟩ := cut_exists V P a
  have j := V.laws.omegaTwo_spec.1.1
  have e := cut_inside c d (j.2.1 _ a₀ _ b₀)
  obtain ⟨l,U,h,f⟩ := (at_stage r (j.1 _ a₀ _ b₀) c w (fun p v => g.valid p v) _).mp m
  obtain ⟨Z,z⟩ := V.relate V.omega P (push Q (V.env U))
    (fun s => V.mem (s 1) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) (by int16410)
  change V.Rel V.omega P Z (fun n p => V.mem p Q ∧ V.atPair U n p) at z
  apply (at_stage r a₀ d w (fun p v => g.valid p v) _).mpr
  refine ⟨l,Z,(V.laws.power_spec _ _).mpr (fun _ v => (t _).mpr (z.1 _ v)),?_⟩
  intro i k
  rw [f i k]
  constructor
  · rintro ⟨p,⟨v,u⟩,m⟩
    exact ⟨p,⟨v,e _ u⟩,(z.2 _ _ k (g.valid _ v)).mpr ⟨u,m⟩⟩
  rintro ⟨p,⟨v,_⟩,m⟩
  obtain ⟨u,h⟩ := (z.2 _ _ k (g.valid _ v)).mp m
  exact ⟨p,⟨v,u⟩,h⟩

end IU13B1.RealRun
