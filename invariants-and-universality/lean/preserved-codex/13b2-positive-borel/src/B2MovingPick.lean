import B2MovingPolicy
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
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

variable {C D' s' r' b' z' h' l' k' : V.obj}

variable {Q'' J' L' Y' M' : a'.ext.obj}

structure movingPick (a : actualAlphabet V δ) (X J : V.obj) (I L : a.ext.obj) : Prop where
  indices : a.ext.Map I (a.emb.j X) a.ext.omega
  letters : a.ext.Map L (a.emb.j X) (a.emb.j (V.app a.H δ))
  least : ∀ u, a.ext.mem u (a.emb.j X) → LeastLegal a.ext (a.emb.j J) a.F u (a.ext.app I u) ∧
    a.ext.app L u = a.ext.app a.F (a.ext.app I u) ∧ a.ext.atPair (a.emb.j J) u (a.ext.app L u)

theorem movingPolicy.pick (p : movingPolicy a' H θ C D X J) :
    ∃ I L, movingPick a' X J I L := by
  obtain ⟨I,L,m,t,g'⟩ := a'.table.2 _ _ p.total
  exact ⟨I,L,m,t,g'⟩

theorem movingPick.old (s : movingPick a' X J I' L') (p : movingPolicy a' H θ C D X J)
    (b : V.mem β δ) (w : V.mem u D) :
    ∃ z, a'.ext.app L' (a'.emb.j (V.ordered β u)) = a'.emb.j z ∧
      V.mem z (V.app a'.H δ) ∧ movingAction a' H θ C β u z := by
  have x := (a'.emb.mem _ _).mpr ((p.domain _).mpr ⟨β,u,b,w,rfl⟩)
  obtain ⟨z,v,e⟩ := (a'.emb.members _ _).mp (s.letters.2 _ x).1
  have m := (s.least _ x).2.2
  rw [← e,a'.emb.graph] at m
  exact ⟨z,e.symm,v,(p.legal _ _ _ b w v).mp m⟩

def readChild (V : ZFCModel.{0}) (z t : V.obj) :=
  ∃ l h e, z = V.ordered l h ∧ h = V.ordered t e

theorem readChild.eq (l u e : V.obj) :
    readChild N₀ (ι.j (movingLetter V l u e)) v' ↔ v' = ι.j u := by
  simp only [movingLetter,ι.ordered]
  constructor
  · rintro ⟨_,_,_,a,b⟩
    exact (ordered_inj (M := N₀) ((ordered_inj (M := N₀) a).2.trans b)).1.symm
  rintro rfl
  exact ⟨_,_,_,rfl,rfl⟩


end IU13B2.Dyadic.InternalTree.Loom
