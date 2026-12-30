import B2RowBoundReps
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


theorem smallCoveredColumn
    (h : Inaccessible V δ) (v : levels V δ H) (u : V.mem U (V.app H δ)) (t : V.isTrans T)
    (m : V.Map q W X) (a : ∀ w, V.mem w T → ∃ b, V.mem b U ∧ V.mem b W ∧ V.app q b = w) :
    V.mem T (V.app H δ) := by
  obtain ⟨D,b⟩ := V.cut U (push W (push q (V.env T)))
    (fun s => V.mem (s 0) (s 1) ∧ ∃ y, V.mem y (s 3) ∧ V.atPair (s 2) (s 0) y) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x U ∧ V.mem x W ∧ ∃ y, V.mem y T ∧ V.atPair q x y at b
  obtain ⟨k,n,e⟩ := chartRestrict m (show V.sub D W from fun _ d => ((b _).mp d).2.1) (fun _ z => z)
  have kt : V.Map k D T := by
    refine ⟨n.1,fun x d => ⟨?_,(n.2 _ d).2⟩⟩
    obtain ⟨_,_,y,c,f₀⟩ := (b _).mp d
    rw [e _ d,map_at m f₀]
    exact c
  refine rank_mem_of_small_transitive_onto h v (rank_member_small h v
    (rank_subset_mem v u (fun _ d => ((b _).mp d).1))) kt ?_ t
  intro y hy
  obtain ⟨x,c,d,rfl⟩ := a _ hy
  have l := (b _).mpr ⟨c,d,_,hy,(m.2 _ d).2⟩
  exact ⟨_,l,e _ l⟩

end IU13B2.Dyadic.InternalTree.Loom
