import B2TraceTypeRequest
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


theorem elasticReply.shortTest {M₀ : V.obj}
    (r : elasticReply G a₀ X τ W A f j μ Y c Z)
    (l : Inaccessible V δ) (base : playBase G δ (V.ordered X f) τ W A)
    (oj : V.Ordinal j) (tj : V.mem τ j) (lim : firstArenaRank V X δ τ)
    (e : futureCell G a₀.H ν N χ z)
    (fw : V.sub f w) (entry : V.mem (V.ordered n (V.ordered u (V.ordered v w))) X)
    (t : rankFragment V V.omega V.empty δ a₀.H G.C (V.app W τ) A X w ν N j (V.succ j))
    (move : localMove V δ a₀.H Z μ ℓ θ R M₀ i (V.app a₀.H η))
    (a : Inaccessible V η) (ed : V.mem η δ) (k : V.mem μ η) (y : V.mem Y (V.app a₀.H η))
    (g : Inaccessible V ℓ) (b : V.mem χ ℓ) :
    V.atPair (V.app move.f Y) c z := by
  have s := a₀.levelsOk
  have tr := base.stages.trans base.rank (at_top _ _)
  have x := (sharp_ambient_ordered_mem_fields tr base.parameter).1
  have h := (sharp_ambient_ordered_mem_fields tr (tr _ x _ entry)).2
  have y' := (sharp_ambient_ordered_mem_fields tr (sharp_ambient_ordered_mem_fields tr h).2).2
  have pw : playBase G δ (V.ordered X w) τ W A :=
    ⟨base.rank,base.stages,base.large,rank_limit_closed_ordered base.stages base.rank lim.1 x y',base.stock⟩
  obtain ⟨U,D,T,P,i₀,row,clip,save,mark,iw,read⟩ := r.marked
  obtain ⟨J,N₁,params,stock,eq⟩ := e.arguments
  obtain ⟨H₁,h₁,rfl⟩ := row.localRank
  have next := nextIn.encode pw l s tj oj h₁ stock eq entry fw t
  have d := move.issuer.ellδ
  have hit := save.accept s l base row r.code e.domain params (l.1.1.1 _ d _ b) next
  exact save.short move a ed k mark ((ord_mem l.1.1 r.law.1).1 _ r.law.2.1 _ iw)
    read y clip r.code.1 b g (e.low l s g d b) hit

end IU13B2.Dyadic.InternalTree.Loom
