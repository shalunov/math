import B2GameWeave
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


structure placeClock (V : ZFCModel.{0}) (Z X : V.obj)  : Prop extends doubleClock V Z where
  even : ∀ i, V.mem i V.omega → ¬V.mem (V.app Z i) X
  odd : ∀ i, V.mem i V.omega → V.mem (V.succ (V.app Z i)) X
  every : ∀ k, V.mem k X → ∃ i, V.mem i V.omega ∧ k = V.succ (V.app Z i)

theorem placeClock.build (V : ZFCModel.{0}) : ∃ Z X, placeClock V Z X := by
  obtain ⟨Z,c⟩ := doubleClock.build V
  obtain ⟨X,u⟩ := V.cut V.omega (push V.omega (V.env Z))
    (fun q => ∃ i j, V.mem i (q 1) ∧ V.atPair (q 2) i j ∧ q 0 = V.succ j) (by sets16410)
  have f : ∀ k, V.mem k X → ∃ i, V.mem i V.omega ∧ k = V.succ (V.app Z i) := by
    intro k h
    obtain ⟨_,i,j,w,m,t⟩ := (u _).mp h
    exact ⟨i,w,t.trans (congrArg V.succ (map_at c.map m).symm)⟩
  refine ⟨Z,X,c,?_,?_,f⟩
  · intro i w y
    obtain ⟨j,l,t⟩ := f _ y
    exact c.gap w l t
  intro i w
  exact (u _).mpr ⟨V.laws.infinity.1.2 _ (c.map.2 _ w).1,i,_,w,(c.map.2 _ w).2,rfl⟩

theorem placeClock.marked (c : placeClock V Z X) (m : V.Map B V.omega Ω) :
    ∃ Q, V.Map Q X Ω ∧ ∀ i, V.mem i V.omega → V.app Q (V.succ (V.app Z i)) = V.app B i := by
  obtain ⟨_,r⟩ := V.relate X Ω (push Z (V.env B))
    (fun q => ∃ i j, V.atPair (q 2) i j ∧ q 0 = V.succ j ∧ V.atPair (q 3) i (q 1))
    (by sets16410)
  obtain ⟨Q,q,t⟩ := select r (by
    intro k y
    obtain ⟨i,w,rfl⟩ := c.every _ y
    exact ⟨_,(m.2 _ w).1,_,_,(c.map.2 _ w).2,rfl,(m.2 _ w).2⟩)
  refine ⟨Q,q,?_⟩
  intro i w
  obtain ⟨j,y,h,e,p⟩ := t _ (c.odd _ w)
  obtain ⟨_,a,b⟩ := c.map.1 _ h
  have l : V.mem j V.omega := (ordered_inj (M:=V) b).1.symm ▸ a
  obtain rfl := map_at c.map h
  obtain rfl := c.distinct w l (.inr rfl) (.inr e)
  exact (map_at m p).symm

end IU13B2.Dyadic.InternalTree.Loom
