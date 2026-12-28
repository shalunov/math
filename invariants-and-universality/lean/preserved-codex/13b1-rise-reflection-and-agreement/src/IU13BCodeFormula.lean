import IU13BCodeUp
import TreeUniversal

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


open IU13B2.Dyadic.InternalTree.SyntaxAll

def Cell (M : ZFCModel.{0}) (o X h t g u y : M.obj) :=
  ∃ r x, y = M.ordered r x ∧ M.mem r X ∧ M.mem x X ∧ Evaluates M o X h t g u r x

set_option maxHeartbeats 12000000 in
theorem formula : Uniform (fun M s => Cell M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) := by
  unfold Cell Evaluates Represents Network Candidate.Bit Candidate.Slot Candidate.Val
    Candidate.Cert Candidate.Step Val Cert Step
  packetFO

theorem pair_in (a : M.mem x X) (b : M.mem y X) :
    M.mem (M.ordered x y) (M.power (M.power X)) := by
  apply (M.laws.power_spec _ _).mpr
  intro p c
  apply (M.laws.power_spec _ _).mpr
  intro q d
  rcases (M.laws.pair_spec _ _ _).mp c with eq|eq <;> subst p
  · exact (((M.laws.pair_spec _ _ _).mp d).elim id id).symm ▸ a
  exact ((M.laws.pair_spec _ _ _).mp d).elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ b)

theorem read_cell (a : M.mem r X) (b : M.mem x X) :
    (M.mem (M.ordered r x) (M.power (M.power X)) ∧ Cell M o X h t g u (M.ordered r x)) ↔
    Evaluates M o X h t g u r x := by
  constructor
  · rintro ⟨_,i,j,e,_,_,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact k
  exact fun k => ⟨pair_in a b,r,x,rfl,a,b,k⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
