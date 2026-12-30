import IU13BMountConstantsMap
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
theorem Next.constant_move {E' F' J' L' i₀ : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (tr : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (pos : CopyPosition M L O J p q₀ i c₀)
    (nw : M.mem n M.omega) (edge : M.atPair O i n) (arrow : StageArrow M J i n f₀)
    (h : Next M (M.app j A) B φ k H' X' j' A s' e D ρ σ)
    (u : OnTerms M Z N P ρ π σ G₀ G j) (q : Stocked M Q)
    (v : ∀ x, M.mem x A → M.app k x = M.app j x)
    (target : Elementary M (M.app j A) q₀ t) (level : M.app L n = A)
    (d : Transfer M Y X Z Q π σ κ ρ E' F' θ J' L')
    (m : Lifted M Q σ κ ρ E' F' H l r T R P G)
    (a₀ : M.mem a ρ) (sub : M.sub (M.app L i) Z)
    (co : Constants M Z κ G₀ a N i₀) (cp : Constants M Q (M.app σ κ) G (M.app σ a) P s)
    (restrict : M.sub f₀ i₀)
    (action : ∀ x, M.mem x (M.app L i) → M.app c₀ x = M.app t (M.app s (M.app π x))) :
    ∃ b, CopyPosition M L O J p q₀ n b ∧
      CopyMove M O J (M.ordered i c₀) (M.ordered n b) ∧
      (∀ x, M.mem x (M.app L i) → M.app b (M.app f₀ x) = M.app c₀ x) ∧
      (∀ x, M.mem x A → M.app b x = M.app t (M.app j' (M.app s' x))) := by
  apply h.native_move orig tr pos nw edge arrow u m.map v target level
  intro x xl
  have xz := sub _ xl
  obtain ⟨f,fz,_,_,_,rfl,old⟩ := co.values _ xz
  have fm := (orig.admissible _ _ _ pos.1 nw (.inr edge) arrow).1
  have e := map_at co.map (restrict _ (fm.2 _ xl).2)
  refine ⟨_,_,_,fz,a₀,e ▸ old,u.read _ _ _ fz a₀ old,?_⟩
  rw [d.constant_square m q u a₀ co cp _ xz,action _ xl]
end IU13B1.Neeman
