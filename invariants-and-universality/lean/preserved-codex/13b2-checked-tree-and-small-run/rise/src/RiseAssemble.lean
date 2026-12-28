import RiseLanguage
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

open SyntaxAll
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Construction Cross

theorem pair_pool (M J : Presentation O) (h : Generic O G)
    (i : Describes Condition φ₀) (j : Describes SyntaxAll.Graph ψ₀)
    (m : Pool V φ₀ M.carrier M.edges V.omega V.empty X N)
    (l : Pool V ψ₀ M.carrier M.edges V.omega V.empty Y R)
    (A : Stock (extension J h)) :
    ∃ W : Presentation (tripleOrder A), h.name N = W.carrier ∧ h.name R = W.edges := by
  have eq := V.laws.ext M.carrier J.carrier fun p => (M.valid p).trans (J.valid p).symm
  obtain ⟨W,c⟩ := clean_exists A
  refine ⟨W,pooled M h m _ ?_,pooled M h l _ ?_⟩
  · intro o z _ k r v
    rw [eq] at k r
    apply value M h v W.carrier
    intro y
    let M' := extension J h
    refine (i M' (h.name ∘ Arg V y o z)).trans ?_
    change CutOut M' (Condition M') (h.name y) (h.name o) (h.name z) ↔ h.name y = W.carrier
    rw [nat_name J h k,zero_name J h r]
    have t (x) := (W.valid x).trans (condition A).symm
    exact (cutoff (V := M') (D := Condition M') (x := h.name y)).trans
      ⟨fun a => M'.laws.ext _ _ (fun x => (a _).trans (t x).symm),fun a x => by rw [a]; exact t x⟩
  · intro o z _ k r v
    rw [eq] at k r
    apply value M h v W.edges
    intro y
    let M' := extension J h
    refine (j M' (h.name ∘ Arg V y o z)).trans ?_
    change CutOut M' (SyntaxAll.Graph M') (h.name y) (h.name o) (h.name z) ↔ h.name y = W.edges
    rw [nat_name J h k,zero_name J h r]
    have t := graph_clean A W c
    exact (cutoff (V := M') (D := SyntaxAll.Graph M') (x := h.name y)).trans
      ⟨fun a => M'.laws.ext _ _ (fun x => (a _).trans (t x).symm),fun a x => by rw [a]; exact t x⟩

end IU13B2.Dyadic.InternalTree.Rise
