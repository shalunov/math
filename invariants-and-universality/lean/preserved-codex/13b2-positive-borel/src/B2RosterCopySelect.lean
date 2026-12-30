import B2RosterCopyPaste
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


def supportedGraph (V : ZFCModel.{0}) (X D j y u C B : V.obj) :=
  ∀ x, V.mem x D → ∃ a, V.mem a C ∧ ∃ s, V.mem s B ∧
    V.atPair u a s ∧ ∃ g, V.mem g X ∧ readsRow V j y x g s

variable {C C' : V.obj}

theorem supportedGraph.pickRows (r : supportedGraph V X D j y u C B)
    (h : V.Map u C' Y) :
    ∃ f s g, V.Map f D C ∧ V.Map s D B ∧ V.Map g D X ∧
      (∀ x, V.mem x D → V.atPair u (V.app f x) (V.app s x)) ∧
      ∀ x, V.mem x D → readsRow V j y x (V.app g x) (V.app s x) := by
  obtain ⟨R,z⟩ := V.relate D C (push B (push u (push X (push j (V.env y)))))
    (fun t => ∃ s, V.mem s (t 2) ∧ V.atPair (t 3) (t 1) s ∧
      ∃ g, V.mem g (t 4) ∧ readsRow V (t 5) (t 6) (t 0) g s)
    (by unfold readsRow; sets16410)
  change V.Rel D C R (fun x a => ∃ s, V.mem s B ∧ V.atPair u a s ∧
    ∃ g, V.mem g X ∧ readsRow V j y x g s) at z
  obtain ⟨f,m,t⟩ := select z r
  obtain ⟨P,p⟩ := V.relate D B (push f (V.env u))
    (fun t => ∃ a, V.atPair (t 2) (t 0) a ∧ V.atPair (t 3) a (t 1)) (by sets16410)
  change V.Rel D B P (fun x s => ∃ a, V.atPair f x a ∧ V.atPair u a s) at p
  obtain ⟨s,b,d⟩ := select p (by
    intro x l
    obtain ⟨_,v,q,_⟩ := t _ l
    exact ⟨_,v,_,(m.2 _ l).2,q⟩)
  have w x (l : V.mem x D) : V.atPair u (V.app f x) (V.app s x) := by
    obtain ⟨a,j,k⟩ := d _ l
    rwa [map_at m j]
  obtain ⟨Z,a⟩ := V.relate D X (push j (push y (V.env s)))
    (fun t => ∃ z, V.atPair (t 4) (t 0) z ∧ readsRow V (t 2) (t 3) (t 0) (t 1) z)
    (by unfold readsRow; sets16410)
  change V.Rel D X Z (fun x g => ∃ z, V.atPair s x z ∧ readsRow V j y x g z) at a
  obtain ⟨g,k,l⟩ := select a (by
    intro x v
    obtain ⟨z,_,q,g,n,o⟩ := t _ v
    rw [← map_at h q,map_at h (w _ v)] at o
    exact ⟨_,n,_,(b.2 _ v).2,o⟩)
  refine ⟨_,_,_,m,b,k,w,?_⟩
  intro x v
  obtain ⟨z,h₁,q⟩ := l _ v
  rwa [map_at b h₁]

end IU13B2.Dyadic.InternalTree.Loom
