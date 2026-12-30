import B2MovingValues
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

variable {A' B' U' n' : a'.ext.obj}

theorem variedSeries.no_copy (r : variedSeries a' H θ C D X J d I' L' Q'' P' U')
    (Z G : a'.ext.obj) : ¬variedCopy a' H θ P' U' L' Z G := by
  rintro ⟨⟨_,gm⟩,el,sq⟩
  have contained n (w : a'.ext.mem n a'.ext.omega) b κ A x
      (e : a'.ext.app U' n = a'.emb.j (clockCell V b κ A x))
      (h : V.mem κ A) :
      a'.ext.mem (a'.ext.app (a'.ext.app G n) (a'.emb.j κ)) Z ∧
      imageRow a'.ext U' G n (a'.ext.app (a'.ext.app G n) (a'.emb.j κ)) := by
    have c := (el _ _ _ _ _ w e).1.2 _ ((a'.emb.mem _ _).mpr h)
    exact ⟨c.1,_,_,_,_,_,_,(r.track.2 _ w).2,clockAt.eq.mpr (e.trans
      (clockInclusion a'.emb b κ A x)),(gm.2 _ w).2,c.2⟩
  have total (n) (w : a'.ext.mem n a'.ext.omega) : ∃ z, a'.ext.mem z Z ∧ imageRow a'.ext U' G n z := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,e,_,a,_⟩ := r.read w
    exact ⟨_,contained _ w _ _ _ _ e a.critical⟩
  obtain ⟨n,z,w,⟨_,_,_,_,_,_,u,v,g',y⟩,least⟩ := mapped_minimum _ _ _ _ total
  obtain ⟨_,b,κ,A,x,l',ℓ,R',Y,j,m,_,_,e,_,a,_,_,_,_,l,t,h,k,c,_⟩ := r.read w
  have z' := (map_at r.track u).symm.trans (e.trans (clockInclusion a'.emb b κ A x))
  have q := (clockCell.unique ((clockAt.eq.mp v).symm.trans z')).2.1
  rw [q,← map_at gm g'] at y
  have hw := a'.ext.laws.infinity.1.2 _ w
  have next := contained _ hw _ _ _ _ k h.critical
  have g := el _ _ _ _ _ hw k
  have f := (g.mem_iff ((a'.emb.mem _ _).mpr h.critical)
    ((a'.emb.mem _ _).mpr (m.step.1.2 _ a.critical).1)).mpr ((a'.emb.mem _ _).mpr (t.bound _ l))
  rw [sq _ _ _ _ _ _ _ _ _ _ m w e k c κ a.critical,map_at (el _ _ _ _ _ w e).1 y] at f
  exact least _ next.1 next.2 f


end IU13B2.Dyadic.InternalTree.Loom
