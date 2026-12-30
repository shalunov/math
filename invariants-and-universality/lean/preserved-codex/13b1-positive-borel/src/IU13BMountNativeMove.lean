import IU13BMountNativeImage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

/-- One edge of the given original diagram. The input is a reading of
the incoming chart on actual terms. The outgoing chart and its root
compatibility are obtained by composition through the selected hull. -/
theorem Next.native_move
    (orig : OriginalTreeDiagram M L O J F)
    (tr : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (pos : CopyPosition M L O J p q₀ i c₀)
    (nw : M.mem n M.omega) (edge : M.atPair O i n) (arrow : StageArrow M J i n f₀)
    (h : Next M (M.app j A) B φ k H' X' j' A s' e D ρ σ)
    (u : OnTerms M Z N P ρ π σ G₀ G j) (g : M.Map G T P)
    (v : ∀ x, M.mem x A → M.app k x = M.app j x)
    (target : Elementary M (M.app j A) q₀ t) (level : M.app L n = A)
    (incoming : ∀ x, M.mem x (M.app L i) → ∃ f a y, M.mem f Z ∧ M.mem a ρ ∧
      M.atPair G₀ (M.ordered f a) (M.app f₀ x) ∧
      M.atPair G (M.ordered (M.app π f) (M.app σ a)) y ∧ M.app c₀ x = M.app t y) :
    ∃ b, CopyPosition M L O J p q₀ n b ∧
      CopyMove M O J (M.ordered i c₀) (M.ordered n b) ∧
      (∀ x, M.mem x (M.app L i) → M.app b (M.app f₀ x) = M.app c₀ x) ∧
      (∀ x, M.mem x A → M.app b x = M.app t (M.app j' (M.app s' x))) := by
  subst A
  obtain ⟨b,el,read,_,rule⟩ := h.mounted_chart u g v target
  have m := (orig.admissible _ _ _ pos.1 nw (.inr edge) arrow).1
  have square x (xl : M.mem x (M.app L i)) : M.app b (M.app f₀ x) = M.app c₀ x := by
    obtain ⟨f,a,y,fz,ar,s,r,eq⟩ := incoming _ xl
    exact (rule _ _ _ _ fz ar (m.2 _ xl).1 s r).trans eq.symm
  refine ⟨b,actual_copy_next orig tr pos nw edge arrow el square,
    ⟨i,c₀,n,b,f₀,rfl,rfl,edge,arrow,?_⟩,square,read⟩
  intro x y z xz xy
  have xl := (pair_domain pos.2.2.1.1 xz).1
  rw [←map_at m xy,←map_at pos.2.2.1.1 xz,←square x xl]
  exact (el.1.2 _ (m.2 _ xl).1).2
end IU13B1.Neeman
