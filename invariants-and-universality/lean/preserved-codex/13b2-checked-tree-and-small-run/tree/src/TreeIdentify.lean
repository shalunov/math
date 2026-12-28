import TreeOmegaTwo
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension SyntaxAll
namespace Construction
variable {φ₀ ψ₀ : Formula} {Ω o h M T' D' A' : V.obj}

variable {O : IU11121.Forcing.Order V.toSets} (B Z : Presentation O)
variable {G : Set V.obj} (h₀ : Generic O G)

theorem pooled_value
    {D : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → M.obj → Prop}
    (code : Describes D φ₀) (n : Chosen V φ₀ B.carrier B.edges V.omega V.empty N)
    (t : (extension Z h₀).obj) (d : ∀ y, (extension Z h₀).mem y t ↔
      D (extension Z h₀) (extension Z h₀).omega (C (extension Z h₀)) (extension Z h₀).empty y) :
    h₀.name N = t := by
  let M := extension Z h₀
  obtain ⟨_,_,_,_,r,_⟩ := n
  apply pooled B h₀ r t
  intro i j w k l m
  have eq := V.laws.ext B.carrier Z.carrier (fun p => (B.valid p).trans (Z.valid p).symm)
  rw [eq] at k l
  apply value B h₀ m t
  intro y
  refine (code M (h₀.name ∘ Arg V y i j)).trans ?_
  change CutOut M (D M) (h₀.name y) (h₀.name i) (h₀.name j) ↔ h₀.name y = t
  rw [nat_name Z h₀ k,zero_name Z h₀ l]
  refine (cutoff (V := M) (D := D M) (x := h₀.name y)).trans ?_
  exact ⟨fun r => M.laws.ext _ _ (fun y => (r _).trans (d y).symm),
    fun r y => by rw [r]; exact d y⟩

theorem grouped (i : Describes Condition φ₀) (j : Describes Graph ψ₀)
    (n : Chosen V φ₀ B.carrier B.edges V.omega V.empty N)
    (r : Chosen V ψ₀ B.carrier B.edges V.omega V.empty R)
    (A : Stock (extension Z h₀)) : ∃ W : Presentation (tripleOrder A),
      h₀.name N = W.carrier ∧ h₀.name R = W.edges := by
  obtain ⟨W,c⟩ := clean_exists A
  exact ⟨W,pooled_value B Z h₀ i n W.carrier (fun x =>
    (W.valid x).trans (condition A).symm),pooled_value B Z h₀ j r W.edges (graph_clean A W c)⟩

theorem sliced (l : Cross.LocalTables Z a N R T' D')
    (s : Spec V B.carrier B.edges a N R T D₀) :
    (∀ p v, Row V T a p v ↔ Row V T' a p v) ∧
      (∀ p v u, Row V D₀ a p (V.ordered v u) ↔ Row V D' a p (V.ordered v u)) := by
  have d : Cross.LocalTables B a N R T' D' :=
    ⟨l.valid,l.comparison,l.carrier,l.edges⟩
  have t := spec B d
  exact ⟨fun p v => (s.1 _ _).trans (t.1 p v).symm,
    fun p v u => (s.2 _ _).trans (t.2 p (V.ordered v u)).symm⟩
end Construction

end IU13B2.Dyadic.InternalTree
