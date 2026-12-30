import B2StrictCopySupport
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


def seedImage (V : ZFCModel.{0}) (X B j K I e A : V.obj) :=
  ∀ x, V.mem x A ↔ V.mem x B ∧ ∃ f, V.mem f X ∧ ∃ D, V.mem D X ∧ V.Map f K D ∧
    ∃ a, V.mem a I ∧ V.atPair (V.app j f) (V.app e a) x

theorem selectedSupport.make (u : selectedSupport V X B j K Y N e I ℓ) :
    ∃ A, seedImage V X B j K I e A := by
  obtain ⟨A,c⟩ := V.cut B (push X (push j (push K (push I (V.env e)))))
    (fun s => ∃ f, V.mem f (s 1) ∧ ∃ D, V.mem D (s 1) ∧ V.Map f (s 3) D ∧
      ∃ a, V.mem a (s 4) ∧ ∃ p, V.atPair (s 2) f p ∧ ∃ v, V.atPair (s 5) a v ∧
        V.atPair p v (s 0)) (by sets16410)
  change ∀ x, V.mem x A ↔ V.mem x B ∧ ∃ f, V.mem f X ∧ ∃ D, V.mem D X ∧ V.Map f K D ∧
    ∃ a, V.mem a I ∧ ∃ p, V.atPair j f p ∧ ∃ v, V.atPair e a v ∧ V.atPair p v x at c
  refine ⟨A,?_⟩
  intro x
  rw [c]
  constructor
  · rintro ⟨w,f,m,D,d,t,a,l,p,r,v,q,b⟩
    exact ⟨w,f,m,D,d,t,a,l,by rw [map_at u.arrow.1 r,map_at u.image.1 q]; exact b⟩
  rintro ⟨w,f,m,D,d,t,a,l,p⟩
  exact ⟨w,f,m,D,d,t,a,l,_,(u.arrow.1.2 _ m).2,_,(u.image.1.2 _ (u.issuer.trans _ u.names _ l)).2,p⟩

theorem seedImage.sub (a : seedImage V X B j K I e A) : V.sub A B :=
  fun _ m => ((a _).mp m).1

variable (s₀' : selectedSupport V X B j K Y N e I ℓ)
variable (d₁ : seedImage V X B j K I e A)

include s₀' d₁ in
theorem selectedSupport.hit (p₀ : ∀ φ, shortChoice V X φ) : innerHit V B A := by
  intro φ x u y v b
  obtain ⟨_,f,m,D,g,t,a,l,r⟩ := (d₁ _).mp u
  have tx := s₀'.source.trans
  have ty := s₀'.high.trans
  have k := s₀'.domain
  have jf := elementary_literal_map_image s₀'.arrow tx ty k g m t
  obtain ⟨U,c,p,h,q,w⟩ := (p₀ φ _ k s₀'.small).1 _ m
  have jp := elementary_literal_map_image s₀'.arrow tx ty k c h q
  have z : innerChosen V B φ (V.app j f) (V.app j p) :=
    ((innerEmbedding.ofFull s₀'.arrow tx ty).read (innerChosen.ticket V φ 0 1)
      (push f (V.env p)) (by rintro (_|n); exact m; exact h)).mp w
  have a₁ := s₀'.cover _ l
  have a₂ := jp.2 _ a₁
  obtain ⟨x',c',b'⟩ := z _ _ a₂.2 _ v ⟨_,r,b⟩
  rw [← map_at jf c',map_at jf r] at b'
  exact ⟨_,(d₁ _).mpr ⟨ty _ (s₀'.arrow.1.2 _ c).1 _ a₂.1,p,h,U,c,q,a,l,a₂.2⟩,b'⟩

end IU13B2.Dyadic.InternalTree.Loom
