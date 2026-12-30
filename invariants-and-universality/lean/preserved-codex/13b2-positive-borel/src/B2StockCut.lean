import B2MoveRecord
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

def issuesAt (V : ZFCModel.{0}) (δ W H κ θ A x : V.obj) :=
  ∃ ℓ R Y j, ∃ m : localMove V δ W H κ ℓ θ R Y j A, x = m.issue.record

theorem moveCode.exact (r : Inaccessible V δ) (v : levels V δ W) (h : V.sub H (V.app W δ))
    (k : V.mem κ δ) (w : V.mem V.omega κ) (t : V.Ordinal θ) (d : V.mem δ θ)
    (a : V.mem A (V.app W δ)) (u : V.isTrans A) (ne : ∃ y, V.mem y A)
    (c : V.mem x (V.app W δ)) :
    moveCode V V.omega δ H κ θ A x ↔ issuesAt V δ W H κ θ A x := by
  constructor
  · rintro ⟨l,Y',B',e,kl,ld,p,I',K',Z',Z'',U',U'',G',F',q',T',f',elem,tr,edge,rec⟩
    have issuer := issuerCode.read r v k w kl ld t d a ne p
    rw [recordAt.eq] at rec
    subst x
    have trans := v.trans r.1.1 (at_top _ _)
    have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y trans
    have target := (split (split (split (split c).2).2).2).1
    exact ⟨l,Y',B',e,⟨T',f',I',K',Z',Z'',U',U'',G',F',q',issuer,u,tr,
      elementary_code.mp elem,edge.read issuer,target,c⟩,rfl⟩
  rintro ⟨l,Y',B',e,m,rfl⟩
  exact ⟨l,Y',B',e,m.issuer.kell,m.issuer.ellδ,issuerCode.write m.issuer h,
    m.I,m.K,m.Z,m.V₀,m.E₁,m.E₂,m.G,m.W₀,m.q,m.T,m.f,elementary_code.mpr m.step,m.after,
    m.writeEdge,recordAt.eq.mpr rfl⟩

theorem actualAlphabet.stock (c : actualAlphabet V δ) (r : Inaccessible V δ)
    (h : V.sub H (V.app c.H δ)) (k : V.mem κ δ) (w : V.mem V.omega κ)
    (t : V.Ordinal θ) (d : V.mem δ θ)
    (a : V.mem A (V.app c.H δ)) (u : V.isTrans A) (ne : ∃ y, V.mem y A) :
    ∃ D, ∀ i, V.mem i D ↔ V.mem i δ ∧ issuesAt V δ c.H H κ θ A (V.app c.ρ i) := by
  obtain ⟨D,y⟩ := V.cut δ
    (push c.ρ (push V.omega (push δ (push H (push κ (push θ (V.env A)))))))
    (fun s => ∃ x, V.atPair (s 1) (s 0) x ∧ moveCode V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) x)
    (by repeat first | apply moveCode.definable | apply ZFCModel.D.some |
          apply ZFCModel.D.both | apply ZFCModel.D.atPair)
  change ∀ i, V.mem i D ↔ V.mem i δ ∧ ∃ x, V.atPair c.ρ i x ∧
    moveCode V V.omega δ H κ θ A x at y
  refine ⟨D,fun i => (y i).trans ⟨?_,?_⟩⟩
  · rintro ⟨b,_,p,f'⟩
    obtain rfl := map_at c.rankMap p
    exact ⟨b,(moveCode.exact r c.levelsOk h k w t d a u ne (c.rankMap.2 _ b).1).mp f'⟩
  rintro ⟨b,p⟩
  have l := c.rankMap.2 _ b
  exact ⟨b,_,l.2,(moveCode.exact r c.levelsOk h k w t d a u ne l.1).mpr p⟩


end IU13B2.Dyadic.InternalTree.Loom
