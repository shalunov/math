import B2LowerRangePull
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


theorem chartHull.selectedRow (h : chartHull V P A T f) (q : chartFinds V A)
    (m : V.mem D A) (n : V.mem K A) (z : V.mem j A)
    (a : V.Map j X B) (a₀ : V.sub D X) (v : NominalSpan V D (V.app j D) j K)
    (w : V.mem y A) (b : V.mem y (V.app j D)) :
    ∃ g, V.mem g A ∧ V.mem g D ∧
      (V.app j g = y ∨ ∃ s, V.mem s A ∧ V.mem s K ∧ V.atPair (V.app j g) s y ∧
        ∀ x, V.atPair (V.app j g) s x → x = y) := by
  have start : ∃ r, chartSource V r D K j y := by
    rcases v _ b with ⟨g,p,rfl⟩|⟨g,l,p,l₀,_,r,d⟩
    · exact ⟨_,_,V.empty,rfl,p,.inl (a.2 _ (a₀ _ p)).2⟩
    exact ⟨_,_,_,rfl,p,.inr ⟨l₀,_,(a.2 _ (a₀ _ p)).2,r,d⟩⟩
  obtain ⟨_,u,g,s,rfl,r,e⟩ := q _ _ _ _ m n z w start
  have l := h.components u
  refine ⟨g,l.1,r,?_⟩
  rcases e with e|⟨b₀,t,eq,y₀,v₀⟩
  · exact .inl (map_at a e)
  exact .inr ⟨s,l.2,b₀,by rw [map_at a eq]; exact y₀,by rw [map_at a eq]; exact v₀⟩

end IU13B2.Dyadic.InternalTree.Loom
