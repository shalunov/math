import B2RebaseBridge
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



theorem rebase.seeds (p : rebase V X Y e A) (h : chartInsert V X) (w : V.mem V.omega X)
    (l : V.mem ℓ X) (u : V.mem I X) (k : ∀ s, V.mem s (V.app e I) ↔
      DistinctFiniteSeed V (V.app e ℓ) s) :
    ∀ s, V.mem s I ↔ DistinctFiniteSeed V ℓ s := by
  have eq := (actual_selected_omega_fixed p.arrow p.source p.target w).1
  have y (s) (sx : V.mem s X) : V.mem s I ↔ subtreeTuples V true ℓ V.omega s := by
    have f := (innerEmbedding.ofFull p.arrow p.source p.target).read
      (earlierTuples V true 0 1 2) (push ℓ (push V.omega (V.env s)))
      (by rintro (_|_|_); exact l; exact w; exact sx)
    change subtreeTuples V true ℓ V.omega s ↔
      subtreeTuples V true (V.app e ℓ) (V.app e V.omega) (V.app e s) at f
    rw [eq,subtreeTuples.distinct (A := V.app e ℓ)] at f
    exact (p.arrow.mem_iff sx u).symm.trans ((k _).trans f.symm)
  intro s
  rw [← subtreeTuples.distinct]
  refine ⟨fun v => (y _ (p.source _ u _ v)).mp v,?_⟩
  intro v
  obtain ⟨n,d,m⟩ := v.1
  have r := chartFinite (p.source _ w) (h.pairs p.source w)
    (fun _ _ => h.value p.source) _ d _ (fixedMapUp (p.source _ l) m)
  exact (y _ r).mpr v

theorem rebase.quotient (p : rebase V X Y e A) (b : V.mem B X)
    (u : V.mem f X) (l : V.mem I X) (k : V.mem K A) (z : V.mem E X) (w : V.mem F X)
    (t : V.mem L X) (r : V.mem q X)
    (d : subtreeQuotient V A (V.app e B) (V.app e f) (V.app e I) K (V.app e E)
      (V.app e F) (V.app e L) (V.app e q)) :
    subtreeQuotient V A B f I K E F L q := by
  have m := (innerEmbedding.ofFull p.arrow p.source p.target).read
    (subtreeQuotient.formula V 0 1 2 3 4 5 6 7 8)
    (push A (push B (push f (push I (push K (push E (push F (push L (V.env q)))))))))
    (by rintro (_|_|_|_|_|_|_|_|n); exact p.low; exact b; exact u; exact l;
        exact p.source _ p.low _ k; exact z; exact w; exact t; exact r)
  apply m.mpr
  change subtreeQuotient V (V.app e A) (V.app e B) (V.app e f) (V.app e I)
    (V.app e K) (V.app e E) (V.app e F) (V.app e L) (V.app e q)
  rwa [p.keeps,p.fixed _ k]

end IU13B2.Dyadic.InternalTree.Loom
