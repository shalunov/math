import B2FullMarkRows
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


/-- A single internally coded choice of functions and supports for
    a supplied sequence in the ambient model. -/
def readsRow (V : ZFCModel.{0}) (j y x f s : V.obj) :=
  ∃ a b, V.atPair j f a ∧ V.atPair y x b ∧ V.atPair a s b ∧
    ∀ t, V.atPair a s t → t = b

theorem localMove.chooseRows (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η)
    (k : V.mem κ η) (m : V.Map y D r.T) :
    ∃ g s, V.Map g D A ∧ V.Map s D r.I ∧
      ∀ x, V.mem x D → readsRow V r.f y x (V.app g x) (V.app s x) := by
  obtain ⟨P,p⟩ := V.relate D A (push r.I (push r.f (V.env y)))
    (fun u => ∃ s, V.mem s (u 2) ∧ readsRow V (u 3) (u 4) (u 0) (u 1) s)
    (by unfold readsRow; sets16410)
  change V.Rel D A P (fun x f => ∃ s, V.mem s r.I ∧ readsRow V r.f y x f s) at p
  obtain ⟨g,t,c⟩ := select p (by
    intro x d
    obtain ⟨f,s,u,i,hit,w⟩ := r.literalRows v h e k (m.2 _ d).1
    exact ⟨f,u,s,i,_,_,(r.step.1.2 _ u).2,(m.2 _ d).2,hit,w⟩)
  obtain ⟨B,b⟩ := V.relate D r.I (push g (push r.f (V.env y)))
    (fun u => ∃ f, V.atPair (u 2) (u 0) f ∧ readsRow V (u 3) (u 4) (u 0) f (u 1))
    (by unfold readsRow; sets16410)
  change V.Rel D r.I B (fun x s => ∃ f, V.atPair g x f ∧ readsRow V r.f y x f s) at b
  obtain ⟨s,u,a⟩ := select b (by
    intro x d
    obtain ⟨z,k,w⟩ := c _ d
    exact ⟨z,k,_,(t.2 _ d).2,w⟩)
  refine ⟨_,_,t,u,?_⟩
  intro x d
  obtain ⟨f,l,w⟩ := a _ d
  rwa [map_at t l]

end IU13B2.Dyadic.InternalTree.Loom
