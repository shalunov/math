import B2SignedAssembly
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

/-- A fixed run using one Levy alphabet and a separate collection of
    branch requests for each original comparison. All conclusions,
    including the exact binary sentence, hold in a single model. -/
theorem final_joint [Countable V.obj] (w : Woodin V δ)
    (s : silverHolds V (silverEvery θ)) (ground : witnessesToTails V θ) :
    ∃ G, ∃ z : Generic (first V) G,
      let W := Ext z
      CH W ∧ allLiteralTails W ∧ ∃ P L T D φ ψ, ∃ sys : Construction.System W P L T D φ ψ,
        GroundResults sys ∧ ∃ G', ∃ g : Generic (internalOrder sys.iter.orderOn) G',
          let M := Cross.graph sys.iter.orderOn
          let E := extension M g
          let δ' := (checkInclusion M g).j (ck z δ)
          Woodin E δ' ∧ E.mem E.omegaTwo δ' ∧ E.sub E.omegaOne δ' ∧ Countable E.obj ∧
          FinalResults sys M g ∧ allLiteralTails E ∧
          ∃ a : actualAlphabet E δ', validateMarked E θ →
            silverHolds E (silverEvery θ) ∧
            ((∀ R, originalSign E R → playedSign E a R) → pairedResult E) := by
  obtain ⟨G,z,h,k,P,L,T,D,φ,ψ,sys,u,G',g,p,j,m,t,b,r⟩ := prepared_run w (ground.obtainAll s)
  obtain ⟨a⟩ := actualAlphabet.make p
  exact ⟨G,z,h,k,P,L,T,D,φ,ψ,sys,u,G',g,p,j,woodinCapacity p j,m,t,b,a,
    fun v => ⟨v.read b,fun l => r (original_decisions fun _ x => (l _ x).decide)⟩⟩

theorem joint_consistency
    (s : IU16410.Consistent (fun V => (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery θ)))
    (ground : ∀ V : ZFCModel.{0}, Countable V.obj → (∃ δ, Woodin V δ) →
      silverHolds V (silverEvery θ) → witnessesToTails V θ)
    (actual : ∀ E : ZFCModel.{0}, Countable E.obj → ∀ δ, Woodin E δ → E.mem E.omegaTwo δ →
      allLiteralTails E → validateMarked E θ)
    (plays : ∀ E : ZFCModel.{0}, Countable E.obj → ∀ δ, Woodin E δ → E.mem E.omegaTwo δ →
      E.sub E.omegaOne δ → allLiteralTails E → silverHolds E (silverEvery θ) →
      ∀ a : actualAlphabet E δ, ∀ R, originalSign E R → playedSign E a R) :
    IU16410.Consistent (fun E => (∃ δ, Woodin E δ ∧ E.mem E.omegaTwo δ) ∧
      silverHolds E (silverEvery θ) ∧ pairedResult E) := by
  obtain ⟨V,u,k⟩ := s
  obtain ⟨δ,w⟩ := countable_woodin u
  have c : Countable (Cross.hull V).obj := Cross.small_hull V
  have y := (silver_hull V _).mpr k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,j,i,m,_,b,a,r⟩ :=
    final_joint w y (ground _ c ⟨_,w⟩ y)
  obtain ⟨v,l⟩ := r (actual _ m _ p j b)
  exact ⟨_,⟨_,p,j⟩,v,l (plays _ m _ p j i b v a)⟩

end IU13B2.Dyadic.InternalTree.Loom
