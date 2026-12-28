import SharpCrossPrefixBinary
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {C C' E E' D D' F F' H H' B R n U : V.obj}

theorem sharp_cross_quantifier_match
    (nodes : V.Product C E D) (nodes' : V.Product C' E' D')
    (br : V.Rel D D' B (sharpCrossCodePrefix V R n))
    (hn : V.mem n V.omega)
    (env : ∀ a, V.mem a E → V.Map a V.omega U)
    (env' : ∀ a, V.mem a E' → V.Map a V.omega U)
    (pushL : ∀ a z, V.mem a E → V.mem z U → ∃ v, V.mem v E ∧ sharpAssignmentPush V a v z)
    (pushR : ∀ a z, V.mem a E' → V.mem z U → ∃ v, V.mem v E' ∧ sharpAssignmentPush V a v z)
    (clip : ∀ p q, V.mem p D → V.atPair H p q → V.mem q D)
    (clip' : ∀ p q, V.mem p D' → V.atPair H' p q → V.mem q D')
    (readH : ∀ p q, V.mem p D → V.mem q D →
      (V.atPair H p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
        V.atPair F c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x))
    (readH' : ∀ p q, V.mem p D' → V.mem q D' →
      (V.atPair H' p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
        V.atPair F' c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x))
    (fwd : ∀ c d x, V.atPair R c d → V.atPair F c x →
      ∃ y, V.mem y C' ∧ V.atPair F' d y ∧ V.atPair R x y)
    (bwd : ∀ c d y, V.atPair R c d → V.atPair F' d y →
      ∃ x, V.mem x C ∧ V.atPair F c x ∧ V.atPair R x y) :
    sharpCrossEdgeMatch V B H H' := by
  intro p q edge
  obtain ⟨dp,dq⟩ := sharp_rel_bound_cross br edge
  obtain ⟨c,d,a,b,pa,qb,h,agree⟩ := (br.2 p q dp dq).mp edge
  have ea := (sharp_node_decode nodes dp pa).2
  have eb := (sharp_node_decode nodes' dq qb).2
  constructor
  · intro x ex
    have dx := clip _ _ dp ex
    obtain ⟨c₁,c₂,a₁,v,z,eq,xe,f,hz,ap⟩ := (readH p x dp dx).mp ex
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (pa.symm.trans eq)
    obtain ⟨y,hy,g,h'⟩ := fwd _ _ _ h f
    obtain ⟨w,ew,bp⟩ := pushR b z eb hz
    have dy := (nodes' _).mpr ⟨y,w,hy,ew,rfl⟩
    have next := sharp_prefix_push (env _ ea) (env _ (sharp_node_decode nodes dx xe).2)
      (env' _ ew) hn ap bp agree
    exact ⟨_,(readH' _ _ dq dy).mpr ⟨d,y,b,w,z,qb,rfl,g,hz,bp⟩,
      (br.2 _ _ dx dy).mpr ⟨c₂,y,v,w,xe,rfl,h',next⟩⟩
  · intro y ey
    have dy := clip' _ _ dq ey
    obtain ⟨d₁,d₂,b₁,w,z,eq,ye,g,hz,bp⟩ := (readH' q y dq dy).mp ey
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (qb.symm.trans eq)
    obtain ⟨x,hx,f,h'⟩ := bwd _ _ _ h g
    obtain ⟨v,ev,ap⟩ := pushL a z ea hz
    have dx := (nodes _).mpr ⟨x,v,hx,ev,rfl⟩
    have next := sharp_prefix_push (env _ ea) (env _ ev)
      (env' _ (sharp_node_decode nodes' dy ye).2) hn ap bp agree
    exact ⟨_,(readH _ _ dp dx).mpr ⟨c,x,a,v,z,pa,rfl,f,hz,ap⟩,
      (br.2 _ _ dx dy).mpr ⟨x,d₂,v,w,rfl,ye,h',next⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
