import B2FiberModel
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.rep (k : fiberIndex V I K f a D) (m : V.Map g₀ D X) :
    V.mem (V.ordered g₀ a) W := by
  have d := (c₀.base.unary.2 _ ((V.laws.power_spec _ _).mpr k.sub)).2
  obtain ⟨y,e,w⟩ := c₀.base.first _ _ d
  rw [← map_at c₀.base.arrow.1 e] at w
  exact (c₀.reps.2 _ (c₀.highRow k.sub m) _ k.label).mpr
    ⟨_,_,d,(w _ k.label).mpr k.hit,k.sub,m⟩

include c₀ in
theorem fiberModel.value (k : fiberIndex V I K f a D) (m : V.Map g₀ D X) :
    V.mem (fiberValue V p g₀ a) T := (c₀.map.2 _ (c₀.rep k m)).1

include c₀ in
theorem fiberModel.pull (y : V.mem x T) :
    ∃ a D g, fiberIndex V I K f a D ∧ V.Map g D X ∧ fiberValue V p g a = x := by
  obtain ⟨r,m,l⟩ := c₀.onto _ y
  obtain ⟨g,s',D,C,rfl,_,b,u,v,z,t⟩ := c₀.reps.entry m
  obtain ⟨_,e,w⟩ := c₀.base.first _ _ u
  exact ⟨_,_,_,⟨b,z,by rw [map_at c₀.base.arrow.1 e]; exact (w _ b).mp v⟩,t,l⟩

include c₀ in
theorem fiberModel.allRows (a₁ : V.mem a I) : fiberIndex V I K f a K :=
  ⟨a₁,fun _ m => m,c₀.base.cover _ a₁⟩

include c₀ in
theorem fiberModel.binary (i : fiberIndex V I K f a D) (j₀ : fiberIndex V I K f b C)
    (m : V.Map g₀ D X) (n : V.Map g₁ C X) (z₀ : V.sub R Z)
    (w : ShortBinaryTest V g₀ g₁ R false) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.atPair (V.app f R) a b := by
  have u := (c₀.base.binary.2 _ ((V.laws.power_spec _ _).mpr z₀)).2
  obtain ⟨_,t,h⟩ := c₀.base.second _ _ u
  have e := h _ ((product_entry c₀.base.labels _ _).mpr ⟨i.label,j₀.label⟩)
  rw [← map_at c₀.base.arrow.1 t] at e
  refine (c₀.mem _ _ (c₀.map.2 _ (c₀.rep i m)).2 _ _
    (c₀.map.2 _ (c₀.rep j₀ n)).2).symm.trans ⟨?_,?_⟩
  · rintro ⟨_,_,_,_,Y,L,l,k,v,d,y⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
    have eq := V.laws.ext _ _ fun z => (v z).trans (w z).symm
    subst Y
    exact e.mp ((map_at c₀.base.binary d).symm ▸ y)
  exact fun r => ⟨_,_,_,_,_,_,rfl,rfl,w,u,e.mpr r⟩


end IU13B2.Dyadic.InternalTree.Loom
