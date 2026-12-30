import B2FiberSyntax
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.syntaxIff (u : codes V n X U) :
    fiberSyntax V n X T U I K f p Y Y' ↔ fiberHolds V n X T U I K f p Y Y' := by
  constructor
  · intro h a D g t k l
    have h' := h a D g t k.label k.sub
      ⟨_,(c₀.base.arrow.1.2 _ (c₀.lowSubset k.sub)).2,k.hit⟩ l.1 l.2.1
    refine (c₀.truthSyntax k l.1).symm.trans (h' ?_)
    intro i iw
    obtain ⟨r,m,e⟩ := l.2.2 _ iw
    refine ⟨r,m.1,?_,_,_,rfl,(c₀.map.2 _ (c₀.rep k m.1)).2,?_⟩
    · intro x a
      have b := l.1.2 _ a
      exact ⟨_,_,b.2,(((u _).mp b.1).2 _ iw).2,
        by rw [← m.2 _ a]; exact (m.1.2 _ a).2⟩
    change V.atPair t i (fiberValue V p r a)
    rw [e]
    exact (l.2.1.2 _ iw).2
  intro h a D g t m q hc e l s'
  obtain ⟨z,b,c⟩ := hc
  have k : fiberIndex V I K f a D := ⟨m,q,by rwa [map_at c₀.base.arrow.1 b]⟩
  refine (c₀.truthSyntax k e).trans (h _ _ _ _ k ⟨e,l,?_⟩)
  intro i iw
  obtain ⟨r,d,w,_,_,rfl,p',t'⟩ := s' _ iw
  refine ⟨r,⟨d,?_⟩,(map_at c₀.map p').trans (map_at l t').symm⟩
  intro x a
  obtain ⟨y,z,c',d',e'⟩ := w _ a
  rw [map_at e c',map_at d e',map_at ((u _).mp (pair_domain e c').2) d']

include c₀ in
theorem fiberModel.relation (u : codes V n X U) (U' : V.obj) :
    ∃ R, V.Rel (V.power U) (V.power U') R (fiberHolds V n X T U I K f p) := by
  obtain ⟨R,w⟩ := V.relate (V.power U) (V.power U')
    (push n (push X (push T (push U (push I (push K (push f (V.env p))))))))
    (fun s => fiberSyntax V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (by unfold fiberSyntax; sets16410)
  change V.Rel (V.power U) (V.power U') R (fiberSyntax V n X T U I K f p) at w
  exact ⟨R,w.1,fun _ _ a b => (w.2 _ _ a b).trans (c₀.syntaxIff u)⟩


end IU13B2.Dyadic.InternalTree.Loom
