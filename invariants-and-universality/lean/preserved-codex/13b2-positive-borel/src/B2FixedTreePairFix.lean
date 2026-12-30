import B2FixedTreePairSource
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

theorem fixedClass.pairs (c : fixedClass a₁ D B q)
    (ka : V.mem a₁.K A) (a : chartLists V A) (g : fixedPairs V A)
    (u : V.mem x B) (v : V.mem y B) : V.mem (V.pair x y) B := by
  obtain ⟨i,r⟩ := a₁.raw
  obtain ⟨x',b,rfl⟩ := c.onto _ u
  obtain ⟨y',d,rfl⟩ := c.onto _ v
  obtain ⟨w,e,h⟩ := fixedSource.pairs r ka a g ((c.points _).mp b) ((c.points _).mp d)
  have j' := (c.points _).mpr e
  rw [c.agree _ b,c.agree _ d,← h,← c.agree _ j']
  exact (c.quotient.2 _ j').1

theorem fixedClass.fixedLabels (c : fixedClass a₁ D B q)
    (ka : V.mem a₁.K A) (a : chartLists V A) (g : fixedPairs V A)
    (d : V.sub a₁.I B) (w : V.sub ℓ B)
    (m : V.Map f B T) (o : V.Onto f B T)
    (t : V.isTrans T) (r : ∀ x y, V.mem x B → V.mem y B →
      (V.mem (V.app f x) (V.app f y) ↔ V.mem x y)) :
    ∀ s, V.mem s a₁.I → V.app f s = s := by
  have h := a₁.issuer
  have lo := ord_mem h.h.1.1 h.ellδ
  have l := fixedCollapseInitial m o t r lo.1 w
  have pair x y (u : V.mem x B ∧ V.app f x = x) (v : V.mem y B ∧ V.app f y = y) :
      V.mem (V.pair x y) B ∧ V.app f (V.pair x y) = V.pair x y := by
    have p := c.pairs ka a g u.1 v.1
    refine ⟨p,fixedCollapsePoint m o t r p ?_ ?_⟩
    · intro z b
      rcases (V.laws.pair_spec _ _ _).mp b with rfl|rfl
      · exact u.1
      exact v.1
    intro z b
    rcases (V.laws.pair_spec _ _ _).mp b with rfl|rfl
    · exact u.2
    exact v.2
  intro s b
  obtain ⟨n,nw,p⟩ := ((a₁.edge.labels _).mp b).1
  have read z (e : V.mem z s) : V.mem z B ∧ V.app f z = z := by
    obtain ⟨i,y,u,v,rfl⟩ := p.1 _ e
    have ix := lo.1 _ (lo.1 _ h.kell _ h.ωκ) _ (V.omega_ord.1 _ nw _ u)
    have x' := And.intro (w _ ix) (l _ ix)
    exact pair _ _ (pair _ _ x' x') (pair _ _ x' ⟨w _ v,l _ v⟩)
  exact fixedCollapsePoint m o t r (d _ b) (fun _ e => (read _ e).1) (fun _ e => (read _ e).2)

end IU13B2.Dyadic.InternalTree.Loom
