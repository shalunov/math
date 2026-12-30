import B2FixedTreeFiber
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

def issuedEdge.asMove (a : issuedEdge V A T f)
    (ta : V.isTrans A) (tt : V.isTrans T) (e : Elementary V A T f) :
    localMove V a.δ a.W a.H a.κ a.ℓ a.θ a.R a.Y a.j A := by
  refine ⟨T,f,a.I,a.K,a.Z,a.V₀,a.E₁,a.E₂,a.G,a.W₀,a.q,a.issuer,ta,tt,e,a.edge,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen a.issuer ta tt e.1 a.edge
    exact o.small
  have w := a.issuer
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen w ta tt e.1 a.edge
  have kx := w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ
  have lx := w.v.ordinals w.h.1.1 (at_top _ _) _ w.ellδ
  have fx := rank_map_mem w.h w.v w.ax o.small e.1
  have pack {x y} (p : V.mem x (V.app a.W a.δ)) (q : V.mem y (V.app a.W a.δ)) :=
    rank_limit_closed_ordered w.v w.h.1.1 (inaccessible_no_last_rank w.h) p q
  exact pack lx (pack kx (pack w.ax (pack o.small (pack fx
      (pack c.labels (pack c.domain (pack c.unary c.binary)))))))

theorem fixedMapUp (s : V.sub Q A) (m : V.Map f D Q) : V.Map f D A :=
  ⟨m.1,fun _ w => ⟨s _ (m.2 _ w).1,(m.2 _ w).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
