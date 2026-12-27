import DouchaBalancedStep16410

/-! Existence of the balanced interval tree for the precise two literal
signed-factor charts. No statement about norms or general amalgams. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

/-- The unweighted balanced evaluation tree on the original signed
chart, supplied original normalized-word products, and original zero
flags. The entire tree and each child-to-root run are internal sets. -/
theorem signed_balanced_evaluation_tree {A C D E n w tags flags p : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ac : M.sub A C) (ad : M.sub A D) (ce : M.sub C E) (de : M.sub D E)
    (exactBase : ∀ x, M.mem x C → M.mem x D → M.mem x A)
    (hn : M.mem n M.omega)
    (W : TaggedFactorWord M Left.group.carrier Right.group.carrier U.group.carrier n w tags)
    (P : WordScan U.group w n p) (F : M.Map flags n M.two)
    (zeroBase : ∀ t, M.mem t n → M.app flags t = M.empty → M.mem (M.app w t) Base.group.carrier)
    (identity : M.app p n = U.group.id) :
    BalancedTreeExists M U.group Base.group.carrier Left.group.carrier Right.group.carrier n w flags p := by
  obtain ⟨f,emb,lit⟩ := signed_chart_inclusion Base U (fun i h => ce i (ac i h))
  have baseToU : M.sub Base.group.carrier U.group.carrier :=
    fun i h => lit i h ▸ (emb.1.1.2 i h).1
  obtain ⟨T,actual⟩ := M.cut n (push w (M.env Base.group.carrier))
    (fun s => OutsideAt M (s 1) (s 2) (s 0)) (dOutsideAt M 1 2 0)
  have ext : ExteriorSet M Base.group.carrier n w T := actual
  have sub : M.sub T n := fun i hi => ((ext i).mp hi).1
  obtain ⟨c,hc,count⟩ := finite_of_le (sub_bound sub) hn
  have S := actual_exterior_count_induction U.group Base.group.carrier Left.group.carrier
    Right.group.carrier baseToU (signed_balanced_tree_step Base Left Right U ac ad ce de exactBase)
  exact S c hc n w tags flags p T ⟨hn,W,P,F,zeroBase,identity,ext,count⟩

end IU16410.DouchaMixed

