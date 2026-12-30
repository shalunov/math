import B2SpanBoundFollow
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


theorem widthToSeeds (b : ∀ s, V.mem s I ↔ DistinctFiniteSeed V ℓ s) : V.AtMost ℓ I := by
  obtain ⟨R,r⟩ := V.relate ℓ I (V.env V.empty)
    (fun t => V.atPair (t 1) (t 2) (t 0)) (by sets16410)
  change V.Rel ℓ I R (fun x y => V.atPair y V.empty x) at r
  have total : ∀ x, V.mem x ℓ → ∃ y, V.mem y I ∧ V.atPair y V.empty x := by
    intro x k
    obtain ⟨f,m,u⟩ := IU1796.History.constant_graph (V.succ V.empty) k
    refine ⟨f,(b _).mpr ⟨⟨_,V.laws.infinity.1.2 _ V.laws.infinity.1.1,?_,?_⟩,?_⟩,?_⟩
    · intro t d
      obtain ⟨i,a,rfl⟩ := m.1 _ d
      exact ⟨_,_,a,(m.2 _ a).1,rfl⟩
    · intro i a
      exact ⟨_,(m.2 _ a).1,(m.2 _ a).2,fun _ l => (map_at m l).symm⟩
    · have single : ∀ y, V.mem y (V.succ V.empty) → y = V.empty :=
        fun _ q => ((V.mem_succ _ _).mp q).resolve_left (V.laws.empty_spec _)
      intro i j t a c
      exact (single _ (pair_domain m a).1).trans (single _ (pair_domain m c).1).symm
    have e := (m.2 _ (at_top _ _)).2
    rwa [u _ (at_top _ _)] at e
  obtain ⟨g,n,v⟩ := select r total
  refine ⟨g,n,?_⟩
  intro x y l p e
  obtain ⟨k,w,t⟩ := ((b _).mp (n.2 _ p).1).1
  have d := v _ l
  rw [e] at d
  exact (map_at t.map d).symm.trans (map_at t.map (v _ p))

end IU13B2.Dyadic.InternalTree.Loom
