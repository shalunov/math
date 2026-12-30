import B2MovingChild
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

theorem requested_walk (p : V.Product δ D X) (f' : V.Map f X D)
    (r : V.Map Q V.omega δ) (start : V.mem u D) :
    ∃ U, V.Map U V.omega D ∧ V.app U V.empty = u ∧
      ∀ n, V.mem n V.omega → V.app U (V.succ n) = V.app f (V.ordered (V.app Q n) (V.app U n)) := by
  obtain ⟨W,w⟩ := V.cartesian V.omega D
  obtain ⟨R,s⟩ := V.relate W W (push Q (V.env f))
    (fun s => ∃ n v b t y m, s 0 = V.ordered n v ∧ V.atPair (s 2) n b ∧
      t = V.ordered b v ∧ V.atPair (s 3) t y ∧ m = V.succ n ∧ s 1 = V.ordered m y)
    (by sets16410)
  change V.Rel W W R (fun a z => ∃ n v b t y m, a = V.ordered n v ∧ V.atPair Q n b ∧
    t = V.ordered b v ∧ V.atPair f t y ∧ m = V.succ n ∧ z = V.ordered m y) at s
  obtain ⟨F,m,h⟩ := select s (by
    intro x k
    obtain ⟨n,v,l,d,rfl⟩ := (w _).mp k
    have i := r.2 _ l
    have o := f'.2 _ ((p _).mpr ⟨_,_,i.1,d,rfl⟩)
    exact ⟨_,(w _).mpr ⟨_,_,V.laws.infinity.1.2 _ l,o.1,rfl⟩,n,v,_,_,_,_,rfl,i.2,rfl,o.2,rfl,rfl⟩)
  obtain ⟨T,g',c⟩ := V.iterate m ((w _).mpr ⟨_,_,V.laws.infinity.1.1,start,rfl⟩)
  have step n (l : V.mem n V.omega) v (e : V.app T n = V.ordered n v) :
      V.app T (V.succ n) = V.ordered (V.succ n) (V.app f (V.ordered (V.app Q n) v)) := by
    have k := g'.2 _ l
    obtain ⟨_,_,_,_,_,_,a,b,rfl,d,rfl,z⟩ := h _ k.1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans a)
    rw [map_at g' (c.2 _ _ _ _ k.2 (m.2 _ k.1).2 rfl),z,map_at r b,map_at f' d]
  have all : ∀ n, V.mem n V.omega → ∃ v, V.mem v D ∧ V.app T n = V.ordered n v := by
    have a : ∀ n, V.mem n V.omega → ∃ v z, V.mem v D ∧ V.atPair T n z ∧ z = V.ordered n v := by
      refine V.induct (push D (V.env T)) (fun s => ∃ v z, V.mem v (s 1) ∧
        V.atPair (s 2) (s 0) z ∧ z = V.ordered (s 0) v) (by sets16410) ?_ ?_
      · exact ⟨u,_,start,c.1,rfl⟩
      rintro n l ⟨v,z,g,b,d⟩
      exact ⟨_,_,(f'.2 _ ((p _).mpr ⟨_,_,(r.2 _ l).1,g,rfl⟩)).1,
        (g'.2 _ (V.laws.infinity.1.2 _ l)).2,step n l v ((map_at g' b).trans d)⟩
    intro n l
    obtain ⟨v,z,k,b,d⟩ := a n l
    exact ⟨_,k,(map_at g' b).trans d⟩
  obtain ⟨_,j⟩ := V.relate V.omega D (V.env T)
    (fun s => ∃ z, V.atPair (s 2) (s 0) z ∧ z = V.ordered (s 0) (s 1)) (by sets16410)
  obtain ⟨U,y,k⟩ := select j (by
    intro n l
    obtain ⟨v,d,e⟩ := all n l
    exact ⟨v,d,_,(g'.2 _ l).2,e⟩)
  have val n (l : V.mem n V.omega) : V.app T n = V.ordered n (V.app U n) := by
    obtain ⟨_,b,e⟩ := k _ l
    exact (map_at g' b).trans e
  exact ⟨U,y,(ordered_inj (M := V) ((val _ V.laws.infinity.1.1).symm.trans (map_at g' c.1))).2,
    fun _ l => (ordered_inj (M := V) ((val _ (V.laws.infinity.1.2 _ l)).symm.trans
      (step _ l _ (val _ l)))).2⟩


end IU13B2.Dyadic.InternalTree.Loom
