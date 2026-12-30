import B2SectionChain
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

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}

theorem strictLink.projection (l : levelTree V γ T) (fm : V.Map f V.omega A)
    (step : ∀ i, V.mem i V.omega → strictLink V γ T (V.app f i) (V.app f (V.succ i))) :
    treePass V γ T := by
  obtain ⟨Y,s₁⟩ := V.cut A (push f (V.env V.omega))
    (fun s => ∃ n, V.mem n (s 2) ∧ V.atPair (s 1) n (s 0)) (by int16410)
  have s₂ (w) : V.mem w Y ↔ ∃ i, V.mem i V.omega ∧ V.app f i = w := by
    rw [s₁]
    exact ⟨fun ⟨_,i,k,e⟩ => ⟨_,k,map_at fm e⟩,fun ⟨i,k,e⟩ =>
      e ▸ And.intro (fm.2 _ k).1 ⟨i,k,(fm.2 _ k).2⟩⟩
  apply l.projection (Y := Y)
  · intro w u
    obtain ⟨i,k,rfl⟩ := (s₂ _).mp u
    obtain ⟨_,_,a,_⟩ := step _ k
    exact ⟨_,a⟩
  · intro w v u r
    obtain ⟨i,b,rfl⟩ := (s₂ _).mp u
    obtain ⟨j,c,rfl⟩ := (s₂ _).mp r
    rcases V.omega_ord.2.2 _ _ b c with rfl|m|m
    · exact .inl (fun _ x => x)
    · exact .inl (strictLink.earlier fm step m c)
    exact .inr (strictLink.earlier fm step m b)
  intro i k
  have r := V.laws.infinity.1.2 _ k
  obtain ⟨n,_,a,_⟩ := step _ r
  exact ⟨n,_,(s₂ _).mpr ⟨_,r,rfl⟩,a,
    strictLink.length fm step r a.2.2 _ ((V.mem_succ _ _).mpr (.inr rfl))⟩

def linkedAt (V : ZFCModel.{0}) (ω γ T x y w v : V.obj) :=
  ∃ i j, V.mem i ω ∧ V.mem j ω ∧ V.Map w i γ ∧ V.Map v j γ ∧
    sectionEntry V T x y i w ∧ sectionEntry V T x y j v ∧ V.mem i j ∧ V.sub w v

theorem linkedAt.level :
    linkedAt V V.omega γ T x y w v ↔ strictLink V γ (sectionLevels V T x y) w v := by
  have z := sectionLevels.read V T x y
  constructor
  · rintro ⟨i,j,m,n,a,b,c,d,e,f⟩
    exact ⟨i,j,⟨m,(z.2 _ m _).mpr c,a⟩,⟨n,(z.2 _ n _).mpr d,b⟩,e,f⟩
  rintro ⟨i,j,⟨m,c,a⟩,⟨n,d,b⟩,e,f⟩
  exact ⟨i,j,m,n,a,b,(z.2 _ m _).mp c,(z.2 _ n _).mp d,e,f⟩

end IU13B2.Dyadic.InternalTree.Loom
