import B2GraphOperations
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

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

variable {ℛ₀ : V.obj → V.obj → Prop} {l l' : Nat}

theorem levelStock.fixed (k : fixedAt V B ℛ₀ 0 κ) (v : fixedAt V B ℛ₀ 0 V.omega)
    (p : V.Product V.omega κ γ) :
    ∃ C F H Y X, levelStock V κ γ C F H Y X ∧
    fixedAt V B ℛ₀ 1 C ∧ fixedAt V B ℛ₀ 2 F ∧ fixedAt V B ℛ₀ 3 H ∧
    fixedAt V B ℛ₀ 4 Y ∧ fixedAt V B ℛ₀ 5 X := by
  have g := v.product k p
  obtain ⟨C,cc,bc⟩ := v.power
  obtain ⟨F,fc,bf⟩ := g.power
  obtain ⟨W,pw⟩ := V.cartesian V.omega γ
  have wc := (v.grow (by decide : 0 ≤ 1)).product g pw
  obtain ⟨H,hc,bh⟩ := wc.power
  obtain ⟨Y,py⟩ := V.cartesian C H
  obtain ⟨X,px⟩ := V.cartesian C Y
  have yc := (cc.grow (by decide : 1 ≤ 3)).product hc py
  have xc := (cc.grow (by decide : 1 ≤ 4)).product yc px
  refine ⟨C,F,H,Y,X,⟨?_,finite_maps_in_stock k.1 p bf,finite_maps_in_stock g.1 pw bh,py,px⟩,
    cc,fc,hc,yc,xc⟩
  intro j n b s
  exact (bc b).mpr ⟨sharp_marked_ordinal_finite_subsets V B j n b s,
    fun i e => V.omega_ord.1 _ n _ (s _ e)⟩

theorem stripLetters.fixed (k : fixedAt V B ℛ₀ 0 κ) (v : fixedAt V B ℛ₀ 0 V.omega)
    (l : fixedAt V B ℛ₀ 0 V.one) (o : V.Ordinal κ) (h : stripLetters V κ γ A D) :
    fixedAt V B ℛ₀ 1 γ ∧ fixedAt V B ℛ₀ 1 A ∧ fixedAt V B ℛ₀ 2 D := by
  have g := v.product k h.product
  obtain ⟨_,ac,dc⟩ := h.inside B o
  refine ⟨g,?_,?_⟩
  · refine fixedAt.collect (s := push κ (V.env V.one))
      (d := (SharpBoundedFormula.someMem 1 (sharpBOrdered 1 3 0)).compile)
      ac (k.cons (fun _ => l)) ?_
    intro x b
    have r := rowIn.push b (rowIn.push k.1 (s := V.env V.one) (fun _ => l.1))
    rw [sharp_sat_bounded _ _ r,h.flag,SharpBoundedFormula.sat_someMem]
    simp only [sharp_bordered_sat,push]
    rfl
  let s := push κ (push γ (V.env V.omega))
  refine fixedAt.collect (s := s)
    (d := (SharpBoundedFormula.someMem 1 (.someMem 3 (.someMem 5
      ((sharpBOrdered 3 1 2).and (sharpBOrdered 1 0 2))))).compile)
    dc ((k.grow (by decide : 0 ≤ 1)).cons (g.cons (fun _ => v.grow (by decide)))) ?_
  intro x b
  have r := rowIn.push b (rowIn.push k.1 (rowIn.push g.1 (s := V.env V.omega) (fun _ => v.1)))
  change V.mem x D ↔ sharpSat V B (push x (push κ (push γ (V.env V.omega)))) _
  rw [sharp_sat_bounded _ _ r]
  simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,sharp_bordered_sat,push]
  constructor
  · intro a
    obtain ⟨u,q,rfl⟩ := h.value.1 _ a
    obtain ⟨j,z,e,t,rfl⟩ := (h.product _).mp q
    rw [map_at h.value (h.digit _ _ e t)]
    exact ⟨z,t,_,q,j,e,rfl,rfl⟩
  rintro ⟨_,t,_,_,j,e,rfl,rfl⟩
  exact h.digit _ _ e t


end IU13B2.Dyadic.InternalTree.Loom
