import B2Collision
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

def playOnTrees (V : ZFCModel.{0}) {δ : V.obj} (a : actualAlphabet V δ)
    (tasks : Set (copyRequest V)) (R γ T U : V.obj) :=
  let E := extension (levyPresentation V δ) a.gen
  let e := checkInclusion (levyPresentation V δ) a.gen
  signedTrees V R γ T U ∧
    ∃ d d', dropped V d ∧ dropped E d' ∧ pairedArenas V E tasks d γ T U
      (e.j (V.app a.H δ)) a.F d' (e.j γ) (e.j T) (e.j U)

variable {a' : actualAlphabet V δ} {tasks : Set (copyRequest V)}

theorem playOnTrees.win_or_collision (p : playOnTrees V a' tasks R γ T U)
    (b : branchAnswers V tasks) :
    won V R ∨ collision (checkInclusion (levyPresentation V δ) a'.gen) γ T U := by
  obtain ⟨s,_,_,q,q',h⟩ := p
  exact h.win_or_collision s b a'.table q q'

theorem playOnTrees.win (p : playOnTrees V a' tasks R γ T U) (b : branchAnswers V tasks)
    (h : ¬ ∃ x y, freshGap (checkInclusion (levyPresentation V δ) a'.gen) γ T U x y) :
    won V R := by
  rcases p.win_or_collision b with s|⟨_,_,_,_,_,_,_,_,_,_,v⟩
  · exact s
  exact (h ⟨_,_,v⟩).elim

theorem levyAssemblies.plays (s : levyAssemblies V a'.gen a'.H a'.F tasks R) :
    ∃ γ T U, playOnTrees V a' tasks R γ T U ∧
      ¬∃ x y, freshGap (checkInclusion (levyPresentation V δ) a'.gen) γ T U x y := by
  obtain ⟨γ,T,U,k,p,q⟩ := s
  obtain ⟨d,m,l⟩ := dropBit_exists V
  obtain ⟨d',m',l'⟩ := dropBit_exists (extension (levyPresentation V δ) a'.gen)
  have e : signedTrees V R γ T U := ⟨k,p.positive,p.negative⟩
  exact ⟨γ,T,U,⟨e,_,_,⟨m,l⟩,⟨m',l'⟩,q d d' ⟨m,l⟩ ⟨m',l'⟩⟩,(e.exact_iff _).mp p⟩

end IU13B2.Dyadic.InternalTree.Loom
