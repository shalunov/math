import B2InsideBack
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


variable {g₀ : V.obj} {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem fixedSlice.intersection (s : fixedSlice a₁ a₂) (h : innerSurround V A Q)
    (k : V.mem κ Q) (c : fixedClass a₁ D B q) (d : fixedClass a₂ L P π) (x : V.obj) :
    V.mem x P ↔ V.mem x B ∧ V.mem x a₂.T := by
  constructor
  · intro v
    refine ⟨?_,d.values _ v⟩
    obtain ⟨u,w,rfl⟩ := d.onto _ v
    have p := (d.points _).mp w
    have t := (c.points _).mpr (s.liftSource p)
    rw [d.agree _ w,(s.quotient _ p.sub).2,← c.agree _ t]
    exact (c.quotient.2 _ t).1
  rintro ⟨v,b⟩
  obtain ⟨u,w,rfl⟩ := c.onto _ v
  rw [c.agree _ w] at b ⊢
  obtain ⟨y,a,r⟩ := s.back h k ((c.points _).mp w) b
  have p := (d.points _).mpr a
  rw [← r,← d.agree _ p]
  exact (d.quotient.2 _ p).1

structure innerChild (a : localMove V δ W H κ ℓ θ R Y j A) (D B q T f g : V.obj) : Prop where
  ground : innerGround V A
  critical : V.mem κ A
  classes : fixedClass a D B q
  map : V.Map f B T
  onto : V.Onto f B T
  inj : V.InjOn f B
  target : V.isTrans T
  mem : ∀ x y, V.mem x B → V.mem y B → (V.mem (V.app f x) (V.app f y) ↔ V.mem x y)
  labels : V.sub a.I B
  support : V.sub ℓ B
  fixed : ∀ s, V.mem s a.I → V.app f s = s
  low : ∀ x, V.mem x ℓ → V.app f x = x
  diag : Elementary V A T g
  reads : ∀ x, V.mem x A → V.app g x = V.app f (V.app a.f x)

end IU13B2.Dyadic.InternalTree.Loom
