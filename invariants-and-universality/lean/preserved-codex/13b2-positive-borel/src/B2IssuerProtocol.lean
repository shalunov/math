import B2IssuerHop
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

variable {G' Q' U' n' i' u'' v'' : a'.ext.obj}

structure runTables (a : actualAlphabet V δ) (d : V.obj) (I G Q : a.ext.obj) : Prop where
  chosen : a.ext.Map G a.ext.omega (a.emb.j (V.app a.H δ))
  request : a.ext.Map Q a.ext.omega (a.emb.j δ)
  read : ∀ i, a.ext.mem i a.ext.omega → a.ext.app G i = a.ext.app a.F (a.ext.app I i)
  target : ∀ i, a.ext.mem i a.ext.omega → a.ext.app Q i = a.ext.app (a.emb.j d) (a.ext.app a.F i)

theorem issuerRun.tables (t : issuerRun a' d R P' I') (s : moveSystem a' H κ θ d R) :
    ∃ G Q, runTables a' d I' G Q := by
  unfold issuerRun at t
  obtain ⟨G,m,p⟩ := joinMaps t.choices.indices a'.table.1
  obtain ⟨Q,r,l⟩ := joinMaps a'.table.1 (lift_map a'.emb s.height.1)
  exact ⟨G,Q,m,r,p,l⟩

theorem runTables.serial (b : runTables a' d I' G' Q') (t : issuerRun a' d R P' I')
    (s : moveSystem a' H κ θ d R) (h : V.sub H (V.app a'.H δ))
    (r : stageStock V δ a'.H H κ D) (q : clockSet a'.ext (a'.emb.j D) U') :
    ∀ u, a'.ext.mem u U' → ∃ v, a'.ext.mem v U' ∧ nextTest a'.ext G' Q' u v := by
  intro u m
  obtain ⟨n,i,A,x,nw,iw,c,rfl⟩ := (q.decode a'.emb r u).mp m
  obtain ⟨β,k,y⟩ := (a'.emb.members _ _).mp (b.request.2 _ nw).1
  obtain ⟨z,l,p,ℓ,R',Y',j',w,g₀,e,_,next⟩ := t.continueAt s h c iw k
  have f := (b.chosen.2 _ l).2
  rw [b.read _ l,e,issuedRecord.lift a'.emb w] at f
  have d' := (b.request.2 _ nw).2
  rw [← y] at d'
  exact ⟨_,(q.decode a'.emb r _).mpr ⟨_,_,_,_,a'.ext.laws.infinity.1.2 _ nw,l,next.next,rfl⟩,
    n,i,_,_,_,z,_,_,_,_,_,_,_,_,_,_,_,clockAt.eq.mpr rfl,clockAt.eq.mpr rfl,rfl,p,d',f,
    recordAt.eq.mpr rfl,(a'.emb.mem _ _).mpr g₀,(a'.emb.graph _ _ _).mpr (w.step.1.2 _ c.test).2⟩


end IU13B2.Dyadic.InternalTree.Loom
