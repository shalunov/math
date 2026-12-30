import B2CompressValues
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



theorem subtreeRoster.outputs (r : subtreeRoster V A I K E W) (u : V.Map b D W)
    (t : V.Product D K P) :
    ∃ B, V.AtMost B P ∧ ∀ z, V.mem z B ↔ ∃ i k, subtreeOutput V b i k z := by
  obtain ⟨B,d⟩ := V.cut A (V.env b) (fun s =>
    ∃ i k, subtreeOutput V (s 1) i k (s 0)) (by unfold subtreeOutput; int16410)
  change ∀ z, V.mem z B ↔ V.mem z A ∧ ∃ i k, subtreeOutput V b i k z at d
  obtain ⟨R,c⟩ := V.relate B P (V.env b) (fun s =>
    ∃ i k, s 1 = V.ordered i k ∧ subtreeOutput V (s 2) i k (s 0))
    (by unfold subtreeOutput; int16410)
  change V.Rel B P R (fun x y => ∃ i k, y = V.ordered i k ∧ subtreeOutput V b i k x) at c
  have e : ∀ z, V.mem z B ↔ ∃ i k, subtreeOutput V b i k z := by
    intro z
    refine ⟨fun l => ((d _).mp l).2,?_⟩
    rintro ⟨i,k,a⟩
    exact (d _).mpr ⟨(a.bounds r u).2.2,_,_,a⟩
  have l : ∀ z, V.mem z B → ∃ y, V.mem y P ∧ ∃ i k,
      y = V.ordered i k ∧ subtreeOutput V b i k z := by
    intro z m
    obtain ⟨i,k,a⟩ := (e _).mp m
    obtain ⟨i',k',_⟩ := a.bounds r u
    exact ⟨_,(t _).mpr ⟨_,_,i',k',rfl⟩,_,_,rfl,a⟩
  obtain ⟨g,m,v⟩ := select c l
  refine ⟨B,⟨g,m,?_⟩,e⟩
  intro x y i j eq
  obtain ⟨s,k,hs,p⟩ := v _ i
  obtain ⟨s',k',hs',p'⟩ := v _ j
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (hs.symm.trans (eq.trans hs'))
  exact p.unique r u p'

theorem subtreeRoster.compress (r : subtreeRoster V A I K E W) (u : V.Map b D W)
    (h : Inaccessible V η) (v : levels V η H) (a : V.mem D (V.app H η))
    (w : V.mem K (V.app H η)) :
    ∃ B p, smallDiagram V B (V.app H η) p ∧
      ∀ z, V.mem z B ↔ ∃ i k, subtreeOutput V b i k z := by
  obtain ⟨P,t⟩ := V.cartesian D K
  obtain ⟨B,c,d⟩ := r.outputs u t
  obtain ⟨β,m,n⟩ := rank_member_small h v (column_product h v a w t)
  obtain ⟨p,q⟩ := smallDiagram.realize h v (A:=B) ⟨β,m,V.trans c n⟩
  exact ⟨_,_,q,d⟩


end IU13B2.Dyadic.InternalTree.Loom
