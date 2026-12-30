import B2OwnRoomTickets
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



theorem relativeTicket.tagRead
    {C : V.obj → (Nat → V.obj) → V.obj → V.obj → V.obj → V.obj → V.obj → Prop} (i : Nat)
    (h : relativeTicket V (fun X s => C X (fun k => s (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (s 7) (s 3) (s 1) (s 0) (s 4))) :
    relativeTicket V (fun X s => ∃ μ p n v N, moveTag V (s i) μ p n v N ∧ C X s μ p n v N) := by
  have p : relativeTicket V (fun X s =>
      ∃ μ u, s i = V.ordered μ u ∧
      ∃ t N, u = V.ordered t N ∧
      ∃ p w, t = V.ordered p w ∧
      ∃ n v, w = V.ordered n v ∧
      C X s μ p n v N) := by
    apply relativeTicket.unpair
    apply relativeTicket.unpair
    apply relativeTicket.unpair
    apply relativeTicket.unpair
    exact h
  apply p.congr
  intro X s
  constructor
  · rintro ⟨μ,u,e,t,N,rfl,p,w,rfl,n,v,rfl,l⟩
    exact ⟨μ,p,n,v,N,e,l⟩
  rintro ⟨μ,p,n,v,N,e,l⟩
  exact ⟨μ,_,e,_,N,rfl,p,_,rfl,n,v,rfl,l⟩

theorem relativeTicket.pointRead
    {C : V.obj → (Nat → V.obj) → V.obj → V.obj → V.obj → V.obj → V.obj → V.obj → Prop} (i : Nat)
    (h : relativeTicket V (fun X s => C X (fun k => s (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (s 9) (s 7) (s 5) (s 3) (s 1) (s 0))) :
    relativeTicket V (fun X s => ∃ a n x y M J, s i = boardPoint V a n x y M J ∧ C X s a n x y M J) := by
  have p : relativeTicket V (fun X s =>
      ∃ a u, s i = V.ordered a u ∧
      ∃ n v, u = V.ordered n v ∧
      ∃ x z, v = V.ordered x z ∧
      ∃ y t, z = V.ordered y t ∧
      ∃ M J, t = V.ordered M J ∧
      C X s a n x y M J) := by
    apply relativeTicket.unpair
    apply relativeTicket.unpair
    apply relativeTicket.unpair
    apply relativeTicket.unpair
    apply relativeTicket.unpair
    exact h
  apply p.congr
  intro X s
  constructor
  · rintro ⟨a,u,e,n,v,rfl,x,z,rfl,y,t,rfl,M,J,rfl,l⟩
    exact ⟨a,n,x,y,M,J,e,l⟩
  rintro ⟨a,n,x,y,M,J,e,l⟩
  exact ⟨a,_,e,n,_,rfl,x,_,rfl,y,_,rfl,M,J,rfl,l⟩


end IU13B2.Dyadic.InternalTree.Loom
