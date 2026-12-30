import B2InsideSurround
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


variable {g₀ : V.obj} {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem fixedSlice.liftSource (s : fixedSlice a₁ a₂) (p : fixedSource a₂ x) :
    fixedSource a₁ x := by
  have sub := a₁.before _ s.inside
  obtain ⟨g,t,C,E,w,z,h,b,d,rfl⟩ := p
  rw [s.labels] at z
  rw [s.alphabet] at h
  rw [s.unary] at b
  exact ⟨_,_,_,_,sub _ w,z,⟨h.1,LevyGraph.of_map (fixedMapUp sub h.2.map)⟩,b,d,rfl⟩

theorem innerSurround.trim (s : innerSurround V A Q) (x : V.mem g₀ A)
    (w : V.mem K Q) (u : V.sub D K) (m : V.Map g₀ D A) :
    ∃ E f, V.sub E D ∧ V.mem f Q ∧ fixedFiber V D g₀ Q E ∧ V.Map f E Q ∧
      ∀ k, V.mem k E → V.app f k = V.app g₀ k := by
  obtain ⟨E,f,d,l,r,e⟩ := fixedFiber.cut m Q
  have z := innerFiber.internal s.fiber x s.mem m d l r e
  refine ⟨E,f,d,s.closed.2 _ w _ z ?_ ?_,l,r,e⟩
  · intro t p
    obtain ⟨i,b,rfl⟩ := r.1 _ p
    exact ⟨_,_,rfl,u _ (d _ b),(r.2 _ b).1⟩
  rintro i y a _ b v rfl
  exact (map_at r v).symm.trans (map_at r a)

end IU13B2.Dyadic.InternalTree.Loom
