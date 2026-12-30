import B2InsideAlgebra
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


theorem innerEmbedding.restrict (e : innerEmbedding V X Y j) (a : innerRules V X)
    (l : innerTables V X) (nx : V.mem V.omega X)
    (b : innerFinite V X) (g : innerFinite V Y) (f : ∀ i, V.mem i V.omega → V.app j i = i)
    (x : V.mem A X) :
    ∃ k, Elementary V A (V.app j A) k ∧ ∀ t, V.mem t A → V.app k t = V.app j t := by
  have read {a b} (aa : V.mem a X) (bb : V.mem b X) :
      V.mem a b ↔ V.mem (V.app j a) (V.app j b) :=
    e.read (relativeTicket.mem V 0 1) (push a (V.env b)) (by rintro (_|i); exact aa; exact bb)
  obtain ⟨k,m₀,h⟩ := chartRestrict e.map (e.tx _ x) (fun _ t => t)
  have m : V.Map k A (V.app j A) := ⟨m₀.1,fun i t =>
    ⟨by rw [h i t]; exact (read (e.tx _ x _ t) x).mp t,(m₀.2 _ t).2⟩⟩
  refine ⟨k,⟨m,?_,?_⟩,h⟩
  · intro t y u v eq
    rw [h _ u,h _ v] at eq
    exact e.inj _ _ (e.tx _ x _ u) (e.tx _ x _ v) eq
  intro n nw U B c d D E min s t u v y
  have w := e.tx _ nx _ nw
  have z := l.contains e.tx b x w nw c
  have d' := e.tuples nw w (f _ nw) x z g c
  have eq : B = V.app j U := V.laws.ext _ _ (fun _ => (d _).trans (d' _).symm)
  subst B
  obtain ⟨H,r⟩ := innerRelation V U (V.app j U) X j
  have c' := e.algebra a z c d' w (e.tx _ w) (fun _ m => f _ (V.omega_ord.1 _ nw _ m)) (f _ nw) r
  obtain ⟨_,_,dx,de⟩ := (r _ _).mp (min H c')
  have q := e.agreement z c d' (e.tx _ w) (fun _ m => f _ (V.omega_ord.1 _ nw _ m))
    x u v (fun i m => (y i m).trans (h _ (((c _).mp u).2 _ m).1))
  rw [q,← map_at e.map de]
  exact read (e.tx _ z _ u) dx

end IU13B2.Dyadic.InternalTree.Loom
