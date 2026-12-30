import B2RegularExternal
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



def stageCount (V : ZFCModel.{0}) (X A : V.obj) :=
  V.mem A X ∧ ∃ g, V.mem g X ∧ V.Map g A V.omega ∧ V.InjOn g A

theorem chartCount.graph (c : Count V D) (m : V.Map f D X) : Count V f := by
  obtain ⟨l,p,q⟩ := c
  obtain ⟨B,b⟩ := V.relate f V.omega (V.env l)
    (fun s => ∃ i y, s 0 = V.ordered i y ∧ V.atPair (s 2) i (s 1)) (by sets16410)
  change V.Rel f V.omega B (fun x a => ∃ i y, x = V.ordered i y ∧ V.atPair l i a) at b
  obtain ⟨g,r,t⟩ := select b (by
    intro x z
    obtain ⟨i,w,rfl⟩ := m.1 _ z
    exact ⟨_,(p.2 _ w).1,_,_,rfl,(p.2 _ w).2⟩)
  refine ⟨_,r,?_⟩
  intro x y x' y' e
  obtain ⟨i,u,rfl,h⟩ := t _ x'
  obtain ⟨j,v,rfl,k⟩ := t _ y'
  obtain rfl := q _ _ (pair_domain p h).1 (pair_domain p k).1
    ((map_at p h).trans (e.trans (map_at p k).symm))
  exact congrArg _ ((map_at m x').symm.trans (map_at m y'))

theorem chartBase.stageCount (b : chartBase V X) (t : V.isTrans X) (c : Count V A)
    (w : V.mem A X) : stageCount V X A := by
  obtain ⟨g,m,h⟩ := c
  exact ⟨w,_,b.small.map ⟨_,m,h⟩ (t _ w) m (t _ b.omega),m,h⟩

structure stageChart (V : ZFCModel.{0}) (D X i : V.obj) : Prop where
  source : V.isTrans D
  target : V.isTrans X
  arrow : Elementary V D X i
  inside : stageCount V X i
  small : stageCount V X D

theorem chartBase.stageChart (b : chartBase V X) (t : V.isTrans X)
    (u : V.isTrans D) (c : Count V D) (e : Elementary V D X i) : stageChart V D X i := by
  obtain ⟨s',m⟩ := b.small.contains u c
  exact ⟨u,t,e,b.stageCount t (chartCount.graph c e.1)
    (b.small.map c s' e.1 (fun _ w => w)),b.stageCount t c m⟩


end IU13B2.Dyadic.InternalTree.Loom
