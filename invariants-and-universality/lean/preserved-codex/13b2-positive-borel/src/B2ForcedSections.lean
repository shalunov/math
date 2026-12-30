import B2UniformRows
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
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

def sectionDef (V : ZFCModel.{0}) (π d K : V.obj) (p : V.obj → V.obj → Prop) :=
  ∀ x y, real V x → real V y → (p x y ↔ sectionSearch V π K d x y)

theorem treeFrom.original {p : V.obj → V.obj → Prop}
    (h : treeFrom V π F d J γ κ A D K T p)
    (w : words V F) (m : V.Map d F V.omega) (l : V.InjOn d F) :
    sectionDef V π d K p := by
  intro x y rx ry
  obtain ⟨_,_,_,body,c⟩ := h
  rw [body.2.2 x y rx ry]
  constructor
  · rintro ⟨a,ar,v,q⟩
    obtain ⟨X,o⟩ := observe_set V K a
    exact ⟨a,X,ar,v,o,mt (closedSectionTree_branch w m l body.1 body.2.1 ar (c.sectionAt o)).mp q⟩
  rintro ⟨a,X,ar,v,o,q⟩
  exact ⟨a,ar,v,mt (closedSectionTree_branch w m l body.1 body.2.1 ar (c.sectionAt o)).mpr q⟩

def uniformSigns (M : Presentation O) (R γ T U π d K L : V.obj) :=
  signedTrees V R γ T U ∧ Grid V π ∧
    sectionDef V π d K (V.atPair R) ∧ sectionDef V π d L (fun x y => ¬V.atPair R x y) ∧
    ∀ {S : Set V.obj} (g : Generic O S),
      let E := extension M g
      let j := check M g
      sectionDef E (j π) (j d) (j K) (ordinalProjection E (j γ) (j T)) ∧
      sectionDef E (j π) (j d) (j L) (ordinalProjection E (j γ) (j U))

theorem signedPayoff.uniform (M : Presentation O) (h : signedPayoff V R) :
    ∃ γ T U π d K L, uniformSigns M R γ T U π d K L := by
  obtain ⟨κ,_,s,b⟩ := uniform_rank_height M
  obtain ⟨γ,T,U,t,π,F,d,J,A,D,K,L,g,w,m,l,_,e,p,z,r⟩ := h.trees s
  refine ⟨γ,T,U,π,d,K,L,t,g,?_,?_,fun {_} f => ?_⟩
  · exact z.original w m l
  · exact r.original w m l
  exact ⟨fun _ _ u v => z.new_pairs (checkInclusion M f) g w m l e p (b f) u v,
    fun _ _ u v => r.new_pairs (checkInclusion M f) g w m l e p (b f) u v⟩

end IU13B2.Dyadic.InternalTree.Loom
