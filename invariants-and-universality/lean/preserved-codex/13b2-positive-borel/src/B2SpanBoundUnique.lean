import B2SpanBoundTrace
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


theorem rowCode.unique
    (e : Elementary V X T i) (a : V.isTrans X) (t : V.isTrans T)
    (u : V.sub I (V.app i K)) (k : V.mem K X) (d : V.mem β X)
    (x₀ : V.mem x (V.app i β))
    (p : rowCode V K I β i x b) (q : rowCode V K I β i y b) : x = y := by
  obtain ⟨f,_,s,U,c,o,r,rfl,z⟩ := p
  obtain ⟨g,_,s',U',c',_,r',eq,z'⟩ := q
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  have law : relativeTicket V (fun _ z => ∀ x, V.mem x (z 0) → ∀ y, V.mem y (z 1) →
      singleRow V (z 2) x y → singleRow V (z 3) x y) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.imp | apply singleRow.ticket
  have m := (pair_domain e.1 c).1
  have n := (pair_domain e.1 c').1
  rw [← map_at e.1 c] at r
  rw [← map_at e.1 c'] at r'
  have hit : singleRow V (V.app i g) s x := ((innerEmbedding.ofFull e a t).read law
    (push K (push β (push f (V.env g)))) (by
      rintro (_|_|_|j)
      · exact k
      · exact d
      · exact m
      exact n)).mp (fun l h v w l₀ => (z' l h v w).mp ((z l h v w).mpr l₀)) _ (u _ o) _ x₀ r
  exact r'.2 _ _ hit.1 rfl

end IU13B2.Dyadic.InternalTree.Loom
