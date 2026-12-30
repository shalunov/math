import B2FactorLiftElementary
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (y₀ : pairedLift V η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ')

include y₀ in
theorem pairedLift.agrees (h : liftedValues V X T T' I K f p e p' j)
    (l : returnCut V A k ℓ i I K E F W p B f L q)
    (l' : returnCut V A k ℓ' i' (V.app e I) K (V.app e E) (V.app e F) W' p'
      (V.app e B) (V.app e f) (V.app e L) (V.app e q))
    (la : V.mem L N₁) (qa : V.mem q N₁) (x₁ : V.mem x B) :
    V.app j x = V.app e x := by
  obtain ⟨r,m,rfl⟩ := l.classes.onto _ x₁
  obtain ⟨g,a,D,Y,rfl,ga,za,v,t,d,n⟩ := l.classes.classes.entry m
  have u := y₀.side
  have m₀ := u.source _ la _ m
  have w := u.arrow.ordered u.source u.target m₀
  rw [u.fixed _ ga] at w
  have l₁ := (u.arrow.mem_iff m₀ la).mpr m
  rw [w] at l₁
  have e₀ := u.arrow.atPair u.source u.target qa (l.classes.map.2 _ m).2
  rw [w] at e₀
  have nx : V.Map g D X := by
    obtain ⟨g',a',D',Y',k₀,_,_,r,_,_,m'⟩ := y₀.near.reps.entry (l.included _ m)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k₀
    exact ⟨n.1,fun _ z => ⟨(pair_domain m' (n.2 _ z).2).2,(n.2 _ z).2⟩⟩
  obtain ⟨_,z₀,v₁⟩ := y₀.near.base.first _ _ v
  have ia : fiberIndex V I K f a D :=
    ⟨za,d,by rw [map_at l.arrow.1 z₀]; exact (v₁ _ za).mp t⟩
  rw [l.agrees _ m] at e₀ ⊢
  exact (h.2.2 _ _ _ ia nx).trans ((l'.agrees _ l₁).symm.trans (map_at l'.classes.map e₀))

end IU13B2.Dyadic.InternalTree.Loom
