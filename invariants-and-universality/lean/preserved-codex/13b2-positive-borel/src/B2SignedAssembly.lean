import B2SignedCases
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

/-- Particular support needed for one original sign. It consists of
    ground trees, a proof of coverage only for new pairs, actual local
    arena data, and answers to the relevant copy requests. -/
def playedSign (V : ZFCModel.{0}) {δ : V.obj} (a : actualAlphabet V δ) (R : V.obj) :=
  ∃ tasks γ T U, playOnTrees V a tasks R γ T U ∧
    (¬∃ x y, freshGap (checkInclusion (levyPresentation V δ) a.gen) γ T U x y) ∧
    branchAnswers V tasks

theorem playedSign.decide {a' : actualAlphabet V δ} (p : playedSign V a' R) : won V R := by
  obtain ⟨_,_,_,_,h,t,b⟩ := p
  exact h.win b t

theorem originalGames.played {a' : actualAlphabet V δ} {tasks : Set (copyRequest V)}
    (h : originalGames V a' tasks) (b : branchAnswers V tasks) (r : originalSign V R) :
    playedSign V a' R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,v,t,m,p,l,k,c,d,o⟩ := r
  obtain ⟨u,w⟩ := h _ _ _ _ _ _ _ _ _ s v t m p l k c d
  rcases o with rfl|rfl
  · obtain ⟨γ,T,U,q,e⟩ := levyAssemblies.plays (a' := a') u
    exact ⟨tasks,γ,T,U,q,e,b⟩
  obtain ⟨γ,T,U,q,e⟩ := levyAssemblies.plays (a' := a') w
  exact ⟨tasks,γ,T,U,q,e,b⟩

/-- Conditional integration. Neither the canonical validator nor the
    arena construction is asserted here. -/
theorem assemble_signed
    (s : IU16410.Consistent (fun V => (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery θ)))
    (ground : ∀ V : ZFCModel.{0}, Countable V.obj → (∃ δ, Woodin V δ) →
      silverHolds V (silverEvery θ) → witnessesToTails V θ)
    (actual : ∀ E : ZFCModel.{0}, Countable E.obj → ∀ δ, Woodin E δ → E.mem E.omegaTwo δ →
      allLiteralTails E → validateMarked E θ)
    (plays : ∀ E : ZFCModel.{0}, Countable E.obj → ∀ δ, Woodin E δ → E.mem E.omegaTwo δ →
      E.sub E.omegaOne δ → allLiteralTails E → silverHolds E (silverEvery θ) →
      ∀ a : actualAlphabet E δ, ∀ R, originalSign E R → playedSign E a R) :
    IU16410.Consistent pairedResult := by
  rcases signed_reduction s with p|⟨W,c,δ,w,p⟩
  · exact p
  rcases p with ⟨y,B,b,l,i,m,h,o⟩|⟨j,k,t,z⟩
  · obtain ⟨J,d⟩ := ground W c ⟨_,w⟩ y B b i m l h
    exact (o J d).elim
  have e := (actual W c δ w j t).read t
  rcases z with ⟨x,_,q⟩|⟨_,a,R,r,h,_⟩
  · obtain ⟨v,u⟩ := (silver_every _ _).mp e x
    exact (q v u).elim
  exact (h.failure (plays W c δ w j k t e a R r).decide).elim

end IU13B2.Dyadic.InternalTree.Loom
