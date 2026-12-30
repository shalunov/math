import B2ChartDemand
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


/-- One internal collapse for the whole array. No charts are included. -/
structure chartHull (V : ZFCModel.{0}) (P A T f : V.obj) : Prop where
  c : Fragment.Collapse V P A T f []
  nats : V.sub V.omega A
  rules : chartRules V A

theorem chartHull.obtain (V : ZFCModel.{0}) (params : List V.obj) :
    ∃ P A T f, chartHull V P A T f ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨P,A,T,f,c,m,q,w⟩ := (chartRules.available V).realize params
  exact ⟨P,A,T,f,⟨c,m,w⟩,q⟩

theorem chartHull.entry (h : chartHull V P A T f) (g : V.Map j X Y)
    (u : V.mem j A) (a₁ : V.mem x A) (a₂ : V.mem x X) : V.mem (V.app j x) A := by
  obtain ⟨z,m,d⟩ := h.rules.2.1 _ _ u a₁ ⟨_,(g.2 _ a₂).2⟩
  exact (map_at g d).symm ▸ m

theorem chartHull.back (h : chartHull V P A T f) (b : V.mem X A)
    (u : V.mem x (V.app f X)) : ∃ y, V.mem y A ∧ V.mem y X ∧ V.app f y = x := by
  obtain ⟨y,c,rfl⟩ := h.c.maps.2 _ (h.c.transitive _ (h.c.maps.1.2 _ b).1 _ u)
  exact ⟨y,c,(h.c.reflects c b).mp u,rfl⟩

def chartOn (V : ZFCModel.{0}) (f X π : V.obj) :=
  V.Map π (V.app f X) X ∧ ∀ x, V.mem x (V.app f X) → V.atPair f (V.app π x) x

theorem chartHull.make (h : chartHull V P A T f) (b : V.mem X A) :
    ∃ π, chartOn V f X π := by
  obtain ⟨r,m⟩ := V.relate (V.app f X) X (V.env f)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel (V.app f X) X r (fun x y => V.atPair f y x) at m
  exact select m (by
    intro x l
    obtain ⟨y,u,q,rfl⟩ := h.back b l
    exact ⟨y,q,(h.c.maps.1.2 _ u).2⟩)

theorem chartOn.lands (u : chartOn V f X π) (h : chartHull V P A T f)
    (g : V.mem x (V.app f X)) : V.mem (V.app π x) A ∧ V.app f (V.app π x) = x :=
  ⟨(pair_domain h.c.maps.1 (u.2 _ g)).1,map_at h.c.maps.1 (u.2 _ g)⟩

theorem chartOn.read (u : chartOn V f X π) (h : chartHull V P A T f)
    (a₁ : V.mem x A) (a₂ : V.mem x X) (b : V.mem X A) :
    V.app π (V.app f x) = x := by
  obtain ⟨c,r⟩ := u.lands h ((h.c.reflects a₁ b).mpr a₂)
  exact h.c.injective _ _ c a₁ r

theorem chartOn.inj (u : chartOn V f X π) (h : chartHull V P A T f) :
    V.InjOn π (V.app f X) := by
  intro x y a₁ a₂ t
  exact (u.lands h a₁).2.symm.trans ((congrArg (V.app f) t).trans (u.lands h a₂).2)

theorem chartOn.mem (u : chartOn V f X π) (h : chartHull V P A T f)
    (a₁ : V.mem x (V.app f X)) (a₂ : V.mem y (V.app f X)) :
    V.mem x y ↔ V.mem (V.app π x) (V.app π y) := by
  obtain ⟨c,r⟩ := u.lands h a₁
  obtain ⟨d,q⟩ := u.lands h a₂
  exact (congrArg₂ V.mem r q) ▸ h.c.reflects c d


end IU13B2.Dyadic.InternalTree.Loom
