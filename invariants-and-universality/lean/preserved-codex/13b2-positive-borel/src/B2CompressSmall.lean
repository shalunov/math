import B2CompressFaithful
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



structure smallDiagram (V : ZFCModel.{0}) (A U p : V.obj) : Prop where
  graph : V.Map p A U
  one : V.InjOn p A
  edge : ∀ x y, V.mem x A → V.mem y A → (V.mem (V.app p x) (V.app p y) ↔ V.mem x y)

/-- Copy just the induced membership diagram, with explicit ordinal markers
    to distinguish objects with identical traces on A. No transitivity or
    ambient smallness of the members of A is required. -/
theorem smallDiagram.realize (h : Inaccessible V η) (v : levels V η H)
    (a : IU13B1.Large.Small V η A) : ∃ p, smallDiagram V A (V.app H η) p := by
  obtain ⟨β,b,j,m,inj⟩ := a
  have o := ord_mem h.1.1 b
  have t := rank_power_mem h v (v.ordinals h.1.1 (at_top _ _) _ (inaccessible_no_last_rank h _ b))
  obtain ⟨E,r⟩ := compressedEdge.graph m (V.power (V.succ β))
  obtain ⟨R,f,g,s'⟩ := compressedEdge.segment o m inj rfl r
  have l := compressedEdge.low h v t g s'
  have d : compressedRule V A j f := fun _ c => compressedEdge.read o m inj r g s' c
  obtain ⟨k,u⟩ := V.relate A (V.app H η) (push j (V.env f)) (fun s =>
    ∃ p i, codedMark V (s 2) (s 0) p i ∧ V.atPair (s 3) p (s 1)) (by unfold codedMark; int16410)
  change V.Rel A (V.app H η) k (fun x y => ∃ p i, codedMark V j x p i ∧ V.atPair f p y) at u
  obtain ⟨p,w,c⟩ := select u (fun _ y =>
    let e := l.2 _ (diagramTag.inside o (m.2 _ y).1)
    ⟨_,e.1,_,_,codedMark.make m y,e.2⟩)
  have eq {x} (i : V.mem x A) : V.app p x = compressedValue V j f x := by
    obtain ⟨q,_,z,fn⟩ := c _ i
    rw [(z.out m).1] at fn
    exact (map_at g fn).symm
  refine ⟨p,w,?_,?_⟩
  · intro x y i l'
    rw [eq i,eq l']
    exact d.injective o m inj i l'
  intro x y i l'
  rw [eq i,eq l']
  exact d.faithful o m inj i l'


end IU13B2.Dyadic.InternalTree.Loom
