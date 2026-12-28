import RiseWalk
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

theorem marked (h : Mark V Z s t) : ∃ K, V.mem (V.ordered t (V.ordered s K)) Z := by
  obtain ⟨_,K,rfl,m⟩ := h
  exact ⟨K,m⟩

/-- One master covers every small family Z whose hits represent Y at
the same stem above each available first assignment. -/
theorem local_fusion (h : ∀ x, V.mem x U → Triple W x) (e : V.mem p U) (j : Count V B) :
    ∃ y, Refines (tripleOrder W) y p ∧ ∀ Z, V.mem Z B → V.sub Z U →
      ∀ Y, DenseTriples W Y → Echo V U Z Y → CoversSet W Z y := by
  obtain ⟨a,q,v,_,_,rfl⟩ := h p e
  obtain ⟨T,d⟩ := valid_stems_exist W
  obtain ⟨S,u,t⟩ := parts W h
  obtain ⟨b,c,l⟩ := settle u ((t a).mpr ⟨q,e⟩) j (stems_count d)
  have k := Cross.lower_hand (h _ e) c
  refine ⟨_,⟨k,h _ e,(Cross.step_simple _ _ _ _ _).mpr ⟨c.2.2,
    ((Cross.step_simple _ _ _ _ _).mp ((tripleOrder W).refl _ k)).2⟩⟩,?_⟩
  intro Z m o Y dense reflect x le
  obtain ⟨z,z₀,lower⟩ := dense.2 _ le.1
  obtain ⟨r,s,K,_,ok,_,rfl⟩ := split_triple W (dense.1 _ z₀)
  obtain ⟨i,n,sub,hit⟩ := l _ _ m ((d _).mpr ⟨ok.1,ok.2.2⟩)
  have rel := ((Cross.step_simple _ _ _ _ _).mp (lower.trans le).2.2).1
  obtain ⟨w,mw⟩ := marked (hit.resolve_right (by
    intro no
    obtain ⟨z,j₀,j₁,j₂⟩ := reflect s i r ((t _).mp n) (down sub rel) ⟨_,K,rfl,z₀⟩
    exact no z ((t _).mpr j₀) j₁ j₂))
  obtain ⟨_,l₀,l₁⟩ := flat (dense.1 _ z₀) (h _ (o _ mw)) (down sub rel)
  exact ⟨_,mw,_,l₀.trans lower,l₁⟩

end IU13B2.Dyadic.InternalTree.Rise
