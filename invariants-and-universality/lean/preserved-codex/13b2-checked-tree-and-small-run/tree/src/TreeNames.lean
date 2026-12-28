import TreeFormulas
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

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

variable {O : IU11121.Forcing.Order V.toSets} (B : Presentation O)
variable {G : Set V.obj} (h : Generic O G) {o : V.obj}

theorem evaluated {φ : Formula}
    {D : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → M.obj → Prop}
    (code : Describes D φ) (n : Mixed V φ B.carrier B.edges o z N)
    (w : Checked V B.carrier V.omega o) (e : Checked V B.carrier V.empty z)
    (a : (extension B h).obj) (d : ∀ t, (extension B h).mem t a ↔
      D (extension B h) (extension B h).omega (C (extension B h)) (extension B h).empty t) :
    h.name N = a := by
  let M := extension B h
  apply value B h n a
  intro y
  refine (code M (h.name ∘ Arg V y o z)).trans ?_
  change CutOut M (D M) (h.name y) (h.name o) (h.name z) ↔ h.name y = a
  rw [nat_name B h w,zero_name B h e]
  refine (cutoff (V := M) (D := D M) (x := h.name y)).trans ?_
  exact ⟨fun r => M.laws.ext _ _ (fun t => (r _).trans (d t).symm),fun r t => by rw [r]; exact d t⟩

def Package (V : ZFCModel.{0}) (φ ψ : Formula) (P E o z N R : V.obj) :=
  ∃ i j, Checked V P o i ∧ Checked V P z j ∧ Mixed V φ P E i j N ∧ Mixed V ψ P E i j R

theorem dPackage (V : ZFCModel.{0}) (φ ψ : Formula) (P E o z N R : Nat) :
    V.D (fun s => Package V φ ψ (s P) (s E) (s o) (s z) (s N) (s R)) := by
  unfold Package
  repeat first | apply dMixed | apply dChecked | apply D.both | apply D.some

theorem package (φ ψ : Formula) : ∃ N R, Package V φ ψ B.carrier B.edges V.omega V.empty N R := by
  obtain ⟨i,o⟩ := labels_total V B.carrier V.omega
  obtain ⟨j,z⟩ := labels_total V B.carrier V.empty
  obtain ⟨_,n⟩ := mix B φ i j
  obtain ⟨_,r⟩ := mix B ψ i j
  exact ⟨_,_,_,_,o,z,n,r⟩

theorem identifies {φ ψ : Formula} (i : Describes Condition φ) (j : Describes Graph ψ)
    (m : Package V φ ψ B.carrier B.edges V.omega V.empty N R)
    (A : Stock (extension B h)) (W : Presentation (tripleOrder A)) (c : Clean A W) :
    h.name N = W.carrier ∧ h.name R = W.edges := by
  obtain ⟨_,_,o,z,n,r⟩ := m
  exact ⟨evaluated B h i n o z W.carrier (fun t =>
    (W.valid t).trans (condition A).symm),evaluated B h j r o z W.edges (graph_clean A W c)⟩

theorem names :
    ∃ N R, ∀ {G : Set V.obj} (h : Generic O G) (A : Stock (extension B h)),
      ∃ W : Presentation (tripleOrder A), h.name N = W.carrier ∧ h.name R = W.edges := by
  obtain ⟨φ,i⟩ := codes Condition conditionF
  obtain ⟨ψ,j⟩ := codes Graph graphF
  obtain ⟨N,R,m⟩ := package B φ ψ
  refine ⟨N,R,?_⟩
  intro G h A
  obtain ⟨W,c⟩ := clean_exists A
  exact ⟨W,identifies B h i j m A W c⟩
end SyntaxAll

end IU13B2.Dyadic.InternalTree
