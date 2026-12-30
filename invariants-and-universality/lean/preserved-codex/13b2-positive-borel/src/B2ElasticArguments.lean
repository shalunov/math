import B2ElasticClause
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


def bendArgs (V : ZFCModel.{0}) (z c : V.obj) :=
  V.atPair z (sharpTag V 0) V.omega ∧ V.atPair z (sharpTag V 1) c ∧
    ∀ i : Nat, V.atPair z (sharpTag V (i+2)) (sharpTag V i)

theorem bendArgs.make (a : V.isTrans A) (o : V.mem V.omega A) (x : V.mem c A) :
    ∃ z, V.Map z V.omega A ∧ bendArgs V z c := by
  obtain ⟨D,d⟩ := V.relate V.omega V.omega (V.env V.empty)
    (fun s => s 0 = s 1) (by sets16410)
  change V.Rel V.omega V.omega D (fun x y => x = y) at d
  obtain ⟨g,m,w⟩ := select d (fun x h => ⟨x,h,rfl⟩)
  obtain ⟨b,s₁,j₁⟩ := sharp_assignment_push_exists x (fixedMapUp (a _ o) m)
  obtain ⟨z,s₂,j₂⟩ := sharp_assignment_push_exists o s₁
  have u : V.atPair b (sharpTag V 0) c := by rw [sharpTag]; exact j₁.1
  refine ⟨z,s₂,by rw [sharpTag]; exact j₂.1,playSlot.shift j₂ u,?_⟩
  intro i
  have μ := emCompiler_sharp_tag_natural V i
  have v : V.atPair g (sharpTag V i) (sharpTag V i) := by
    have h := (m.2 _ μ).2
    rwa [← w _ μ] at h
  exact playSlot.shift j₂ (playSlot.shift j₁ v)

end IU13B2.Dyadic.InternalTree.Loom
