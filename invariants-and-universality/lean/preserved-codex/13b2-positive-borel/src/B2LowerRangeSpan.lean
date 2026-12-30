import B2LowerRangeTrim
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


theorem regularSpan (a : Elementary V X B j) (x : V.isTrans X) (y : V.isTrans B)
    (d : V.mem D X) (dt : V.isTrans D) (k : V.mem K D) (b : V.sub I (V.app j K))
    (t : ∀ f, V.mem f X → ∃ g, V.mem g D ∧ trimOne V K D f g)
    (s' : NominalSpan V X B j I) : NominalSpan V D (V.app j D) j I := by
  have c := innerEmbedding.ofFull a x y
  intro z m
  rcases s' z (y _ (a.1.2 _ d).1 _ m) with ⟨u,p,rfl⟩|⟨f,l,p,q,_,r,v⟩
  · exact .inl ⟨_,(c.member p d).mp m,rfl⟩
  obtain ⟨g,u,w⟩ := t _ p
  have w' : trimOne V (V.app j K) (V.app j D) (V.app j f) (V.app j g) :=
    (c.read (trimOne.ticket V 0 1 2 3) (push K (push D (push f (V.env g))))
      (by rintro (_|_|_|n); exact x _ d _ k; exact d; exact p; exact x _ d _ u)).mp w
  obtain ⟨z₀,j₀,j₁⟩ := w'.2 _ (b _ q) _ m r
  have e := v _ j₀
  subst z₀
  exact .inr ⟨g,l,u,q,(a.map_trans y d dt) _ ((c.member (x _ d _ k) d).mpr k) _
    (b _ q),j₁,fun _ z' => (map_at w'.1 z').symm.trans (map_at w'.1 j₁)⟩

end IU13B2.Dyadic.InternalTree.Loom
