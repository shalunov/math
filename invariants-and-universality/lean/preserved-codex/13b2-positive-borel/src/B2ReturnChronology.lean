import B2ReturnLarger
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


variable {M₁ g₁ : V.obj} {r₂' : localMove V δ a₀.H Z κ ℓ θ R M₁ g₁ (V.app a₀.H η)}
    {r₃' : localMove V δ a₀.H Z κ ℓ θ R M₁ g₁ (V.app a₀.H σ)}

theorem returnFrame.originalIn (p : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₁ g₁ r₂')
    (s : fixedSlice r₃' r₂') : V.mem (V.app a₀.H η) r₃'.T := by
  have c := (r₃'.step.1.2 _ s.inside).1
  rw [← s.target] at c
  exact r₃'.after _ c _ p.parent

theorem returnFrame.projectAfter (p : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₁ g₁ r₂')
    (s : fixedSlice r₃' r₂') (a : returnSystem V r₃'.T μ ν) :
    returnComparison V r₃'.T (V.app a₀.H η) μ ν := by
  obtain ⟨T,i,I,K,Z,R,E,F,W,q,c,b⟩ := a
  obtain ⟨L,v⟩ := a₀.levelsOk.restrict r₂'.issuer.h.1.1 p.small
  have u := a₀.levelsOk.agree v r₂'.issuer.h.1.1 (below_top p.small) (at_top _ _)
  have x := p.originalIn s
  have z : V.mem (V.app L η) r₃'.T := by rw [← u]; exact x
  obtain ⟨B,f,P,j,t⟩ := b _ _ p.large v p.before z
  rw [← u] at t
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,t⟩

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)

include h l symbol d₀ o dt pr st in
theorem firstBook.nextWidth (p : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₁ g₁ r₂')
    (s : fixedSlice r₃' r₂') (a : Inaccessible V σ) (sd : V.mem σ δ)
    (b : V.mem ℓ ν) (u : V.mem ν σ) :
    ∀ w, V.mem μ w → V.mem w ν → returnComparison V r₃'.T (V.app a₀.H η) μ w := by
  have kn := (ord_mem a.1.1 u).1 _ b _ r₂'.issuer.kell
  have r := h.returnLarger l symbol d₀ o dt pr st r₃' (p.mounted.expand s) a sd kn u p.reads
  have y := a₀.levelsOk.ordinals l.1.1.1 (below_top sd) _ u
  have v := r₃'.step.ordinal_sub_image r₃'.before r₃'.after y (ord_mem a.1.1 u)
  exact fun w t q => p.projectAfter s (r w (v _ q) t)

end IU13B2.Dyadic.InternalTree.Loom
