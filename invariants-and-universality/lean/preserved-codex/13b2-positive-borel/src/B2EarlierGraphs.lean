import B2EarlierDirectory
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


def earlierGraphs (V : ZFCModel.{0}) (A D P : V.obj) :=
  ∀ B f, V.atPair P B f ↔ V.mem B D ∧ V.mem f D ∧ V.isTrans B ∧ Elementary V A B f

theorem earlierGraphs.make (A D : V.obj)
    (h : Inaccessible V δ) (v : levels V δ W) (s : V.mem D (V.app W δ)) :
    ∃ P, V.mem P (V.app W δ) ∧ earlierGraphs V A D P := by
  obtain ⟨P,r⟩ := V.relate D D (push V.omega (V.env A))
    (fun s => V.isTrans (s 0) ∧ internalElementary V (s 2) (s 3) (s 0) (s 1))
    (by apply ZFCModel.D.both; · unfold Sets.isTrans; sets16410
        apply move_elementary)
  change V.Rel D D P (fun b f => V.isTrans b ∧ internalElementary V V.omega A b f) at r
  obtain ⟨C,p⟩ := V.cartesian D D
  refine ⟨P,rank_subset_mem v (column_product h v s s p) (fun _ t => (p _).mpr (r.1 _ t)),?_⟩
  intro b f
  constructor
  · intro u
    obtain ⟨x,y,a,w,eq⟩ := r.1 _ u
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    have y' := (r.2 _ _ a w).mp u
    exact ⟨a,w,y'.1,elementary_code.mp y'.2⟩
  exact fun ⟨a,w,t,e⟩ => (r.2 _ _ a w).mpr ⟨t,elementary_code.mpr e⟩

theorem earlierGraphs.maps (p : earlierGraphs V A D P)
    (e : innerEmbedding V X Y j) (a : V.mem A X) (z : V.mem P X)
    (r : V.atPair (V.app j P) B f) :
    V.isTrans B ∧ V.Map f (V.app j A) B := by
  have u : relativeTicket V (fun _ s => ∀ b f, V.atPair (s 0) b f →
      V.isTrans b ∧ V.Map f (s 1) b) := by
    apply relativeTicket.eachEdge
    apply relativeTicket.both
    · apply relativeTicket.inside
      apply relativeTicket.sub
    apply relativeTicket.map
  exact (e.read u (push P (V.env A)) (by rintro (_|n); exact z; exact a)).mp
    (fun _ _ t => ⟨((p _ _).mp t).2.2.1,((p _ _).mp t).2.2.2.1⟩) B f r

end IU13B2.Dyadic.InternalTree.Loom
