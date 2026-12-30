import B2ChartRoster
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


theorem chartCopy.extendRow (c : chartCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E)
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j)
    (ik : TreeStep V (V.app f I) i k) (nm : V.mem n m) (mw : V.mem m V.omega)
    (u : NodeCanonicalRow V n E (V.app f J) k (V.app R k) i σ)
    (v : NodeCanonicalRow V m E (V.app f J) ℓ (V.app R ℓ) i τ)
    (s : V.atPair σ x y) :
    V.mem y (V.app L k) ∧ V.atPair τ x (V.app j y) := by
  obtain ⟨a,b,ea,jb,r⟩ := u
  obtain ⟨a',d,ea',jd,t⟩ := v
  have eq := e.unique _ _ _ ea ea'
  subst a'
  have w := c.placed
  have z := w.diag
  have iw := e.index _ _ ea
  have kl' := (w.hull.order w.order kw lw).mpr kl
  obtain ⟨g,arrow⟩ := z.arrow _ _ kw lw (.inr kl')
  obtain ⟨⟨l,ln,h⟩,u,bx,u₁⟩ := (r _ _).mp s
  have u₂ := (z.admissible i k b iw kw ik jb).1
  have xu := (pair_domain u₂ bx).1
  have uk := (pair_domain u₂ bx).2
  have square := c.squares kw lw (.inr kl) arrow j₁ u uk
  rw [map_at (c.run.maps _ kw) u₁] at square
  have read := z.cocycle i k ℓ b g d iw kw lw ik (.inr kl') jb arrow jd x xu
  rw [map_at u₂ bx] at read
  have il : TreeStep V (V.app f I) i ℓ := by
    rcases ik with rfl|t
    · exact .inr kl'
    exact .inr (w.hull.transitive w.order w.tree.trans _ _ _ t kl')
  have dx := ((z.admissible i ℓ d iw lw il jd).1.2 _ xu)
  rw [read] at dx
  exact ⟨(pair_domain (c.run.maps _ kw) u₁).2,(t _ _).mpr
    ⟨⟨_,(ord_mem V.omega_ord mw).1 _ nm _ ln,h⟩,_,dx.2,
      square ▸ ((c.run.maps _ lw).2 _ dx.1).2⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
