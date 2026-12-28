import IU13BDecodeMachine

namespace IU13B1.Decode
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}
variable {Z : M.obj}
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

open IU13B1.Guard IU13B1.Bound
variable {ξ : Formula}
variable {W₁ W₂ : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop}


theorem genuine [Countable M.obj] (mac : Machine yes W₁)
    (L : Presentation P) (g : Generic P G)
    (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (realb : real (extension L g) (g.name b)) (hx : real M x)
    (co : Checked M L.carrier M.omega o) (ch : Checked M L.carrier h H)
    (cz : Checked M L.carrier M.empty z) (ct : Checked M L.carrier (M.succ M.one) t)
    (cx : Checked M L.carrier x x₀)
    (sig : sign yes ((extension L g).atPair (g.name U) (g.name b) (check L g x)))
    (m : p ∈ G) (n : q ∈ G) :
    ∃ r, M.atPair L.edges r q ∧
      Route W₁ yes M L.edges (M.power L.carrier) p r U o H z t b x₀ := by
  let N := extension L g
  let j := checkInclusion L g
  have e : Query yes N (g.name ∘ vec o H z t b x₀) := by
    change Answers N yes (g.name o) (g.name H) (g.name z) (g.name t) (g.name z)
      (g.name b) (g.name x₀)
    rw [←check_eq L g co,←check_eq L g ch,←check_eq L g cz,←check_eq L g ct,←check_eq L g cx]
    change Answers N yes (j.j M.omega) (j.j h) (j.j M.empty) (j.j (M.succ M.one))
      (j.j M.empty) (g.name b) (j.j x)
    rw [j.natural]
    apply (answers_iff yes (real_image j hx)).mpr
    exact (congrArg (sign yes) (propext (ev g _ _ realb (real_image j hx)))) ▸ sig
  obtain ⟨a,i,k⟩ := persist (L := L) (env := vec o H z t b x₀)
    (answersP yes 0 1 2 3 2 4 5).1 g e
  obtain ⟨u,l,h'⟩ := (holds_sign L g yes (rawOrderedName M p b x₀) U).mp (by
    rw [raw_ordered L g m,←check_eq L g cx]
    exact sig)
  obtain ⟨v,j₀,w,e₀⟩ := g.directed _ n _ i
  obtain ⟨r,_,s,y⟩ := g.directed _ j₀ _ l
  exact ⟨r,(L.edge _ _).mpr (s.trans w),_,rfl,
    (assertion (ordered L) yes).mpr (lower_sign L yes h' y),
    mac.2.1 L _ _ (weaken L ((L.edge _ _).mpr (s.trans e₀)) k)⟩

end IU13B1.Decode
