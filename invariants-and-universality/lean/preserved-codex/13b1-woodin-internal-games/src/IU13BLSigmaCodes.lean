import IU13BLOutcomes
import IU13BWordUpPackets
import IU13BLSigmaLift
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}
variable {A B C P Y Q T : M.obj}

theorem sigma_codes (N : Numbering M k) (p : M.Product (M.power M.omega) (M.power M.omega) P) :
    SigmaTwo M A ↔ ∃ r, real M r ∧ Defines M A (Hit M M.omega k r) := by
  constructor
  · rintro ⟨_,o,h⟩
    exact defines_code N o h
  rintro ⟨r,hr,h⟩
  obtain ⟨Y,m⟩ := M.map_space M.omega M.omega
  obtain ⟨Q,q⟩ := M.cartesian Y Y
  obtain ⟨T,t⟩ := M.cartesian P Q
  obtain ⟨U,_,c,u⟩ := simultaneous_open N p m q t
  refine ⟨M.app U r,((u _).mpr ⟨r,hr,rfl⟩).2,fun x y hx hy => (h x y hx hy).trans ?_⟩
  exact exists_congr fun _ => and_congr_right fun v =>
    forall_congr' fun _ => imp_congr_right fun j => (c _ hr _ _ _ _ hx hy v j).symm

theorem numbering_family (N : Numbering M k) (r : real M i) :
    Numbering E (e.j k) ∧ real E (e.j i) ∧
    ∀ x y, Possible M k i x y → Possible E (e.j k) (e.j i) (e.j x) (e.j y) :=
  ⟨numbering_image e N,real_image e r,fun _ _ => possible_up e N⟩

end IU13B.ModelBT.Wadge.Projective
