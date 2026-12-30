import B2OriginalObstruction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

variable {θ : SilverLanguage.Formula (Fin 2)}

def pairedResult (V : ZFCModel.{0}) := sameWorldBT V ∧ IU13B.ModelBT.Conclusion V

def signedCases (V : ZFCModel.{0}) (δ : V.obj) (θ : SilverLanguage.Formula (Fin 2)) :=
  (silverHolds V (silverEvery θ) ∧ missingGround V θ) ∨
    (V.mem V.omegaTwo δ ∧ V.sub V.omegaOne δ ∧ allLiteralTails V ∧
      ((∃ x, badWitness V θ x) ∨
        (silverHolds V (silverEvery θ) ∧ ∃ a : actualAlphabet V δ,
          ∃ R, obstructedSign V a R)))

theorem signed_reduction (s : IU16410.Consistent (fun V =>
    (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery θ))) :
    IU16410.Consistent pairedResult ∨ ∃ V : ZFCModel.{0}, Countable V.obj ∧
      ∃ δ, Woodin V δ ∧ signedCases V δ θ := by
  obtain ⟨M,k,r⟩ := s
  obtain ⟨δ,w⟩ := countable_woodin k
  let V := Cross.hull M
  have c : Countable V.obj := Cross.small_hull M
  have h : silverHolds V (silverEvery θ) := (silver_hull M _).mpr r
  by_cases y : missingGround V θ
  · exact .inr ⟨V,c,δ,w,.inl ⟨h,y⟩⟩
  have q : witnessesToTails V θ := by
    intro B b o u l j
    exact Classical.byContradiction fun a => y ⟨B,b,l,o,u,j,fun J v => a ⟨J,v⟩⟩
  obtain ⟨G,z,_,_,P,L,T,D,φ,ψ,sys,_,G',g,p,b,m,_,t,d⟩ := prepared_run w (q.obtainAll h)
  let N := Cross.graph sys.iter.orderOn
  let E := extension N g
  let δ' := (checkInclusion N g).j (ck z δ)
  by_cases f : finalDecisions N g
  · exact .inl ⟨_,d f⟩
  refine .inr ⟨E,m,δ',p,.inr ⟨b,woodinCapacity p b,t,?_⟩⟩
  by_cases j : silverHolds E (silverEvery θ)
  · obtain ⟨a⟩ := actualAlphabet.make p
    exact .inr ⟨j,a,final_obstruction a f⟩
  left
  by_contra n
  apply j
  apply (silver_every _ _).mpr
  intro x
  exact Classical.byContradiction fun l => n ⟨x,t.everySet x,fun y i => l ⟨y,i⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
