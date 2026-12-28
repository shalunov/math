import SharpGroundTruthTable
import SharpPrefixEdges
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {C C' E E' D D' F F' L L' B R n : V.obj}

def sharpCrossCodePrefix (V : ZFCModel.{0}) (R n p q : V.obj) : Prop :=
  ∃ c d a b, p = V.ordered c a ∧ q = V.ordered d b ∧ V.atPair R c d ∧
    sharpAssignmentAgree V n a b

theorem sharp_cross_prefix_relation (V : ZFCModel.{0}) (D D' R n : V.obj) :
    ∃ B, V.Rel D D' B (sharpCrossCodePrefix V R n) := by
  obtain ⟨B,r⟩ := V.relate D D' (push R (V.env n))
    (fun s => sharpCrossCodePrefix V (s 2) (s 3) (s 0) (s 1))
    (by unfold sharpCrossCodePrefix sharpAssignmentAgree; int16410)
  exact ⟨B,r⟩

theorem sharp_rel_bound_cross {V : ZFCModel.{0}} {X Y B : V.obj}
    {P : V.obj → V.obj → Prop} (r : V.Rel X Y B P) {p q : V.obj}
    (h : V.atPair B p q) : V.mem p X ∧ V.mem q Y := by
  obtain ⟨a,b,ha,hb,e⟩ := r.1 _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact ⟨ha,hb⟩

theorem sharp_node_decode {V : ZFCModel.{0}} {C E D p c a : V.obj}
    (prod : V.Product C E D) (hp : V.mem p D) (e : p = V.ordered c a) :
    V.mem c C ∧ V.mem a E := by
  obtain ⟨x,y,hx,hy,r⟩ := (prod p).mp hp
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans r)
  exact ⟨hx,hy⟩

theorem sharp_cross_binary_match
    (nodes : V.Product C E D) (nodes' : V.Product C' E' D')
    (br : V.Rel D D' B (sharpCrossCodePrefix V R n))
    (r : V.Rel D D L (fun p q => ∃ c c' e, p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair F c c'))
    (r' : V.Rel D' D' L' (fun p q => ∃ c c' e, p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair F' c c'))
    (fwd : ∀ c d x, V.atPair R c d → V.atPair F c x →
      ∃ y, V.mem y C' ∧ V.atPair F' d y ∧ V.atPair R x y)
    (bwd : ∀ c d y, V.atPair R c d → V.atPair F' d y →
      ∃ x, V.mem x C ∧ V.atPair F c x ∧ V.atPair R x y) :
    sharpCrossEdgeMatch V B L L' := by
  intro p q edge
  obtain ⟨dp,dq⟩ := sharp_rel_bound_cross br edge
  obtain ⟨c,d,a,b,pa,qb,h,agree⟩ := (br.2 p q dp dq).mp edge
  constructor
  · intro x ex
    have dx := (sharp_rel_bound_cross r ex).2
    obtain ⟨c₁,c₂,a₁,eq,xe,f⟩ := (r.2 p x dp dx).mp ex
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (pa.symm.trans eq)
    obtain ⟨y,hy,g,h'⟩ := fwd _ _ _ h f
    have dy := (nodes' _).mpr ⟨y,b,hy,(sharp_node_decode nodes' dq qb).2,rfl⟩
    exact ⟨_,(r'.2 _ _ dq dy).mpr ⟨d,y,b,qb,rfl,g⟩,
      (br.2 _ _ dx dy).mpr ⟨c₂,y,a,b,xe,rfl,h',agree⟩⟩
  · intro y ey
    have dy := (sharp_rel_bound_cross r' ey).2
    obtain ⟨d₁,d₂,b₁,eq,ye,g⟩ := (r'.2 q y dq dy).mp ey
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (qb.symm.trans eq)
    obtain ⟨x,hx,f,h'⟩ := bwd _ _ _ h g
    have dx := (nodes _).mpr ⟨x,a,hx,(sharp_node_decode nodes dp pa).2,rfl⟩
    exact ⟨_,(r.2 _ _ dp dx).mpr ⟨c,x,a,pa,rfl,f⟩,
      (br.2 _ _ dx dy).mpr ⟨x,d₂,a,b,rfl,ye,h',agree⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
