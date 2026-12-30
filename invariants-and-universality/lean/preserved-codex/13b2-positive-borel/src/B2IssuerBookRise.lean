import B2IssuerBookChoose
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


theorem risingStock.fromSteps (m : V.Map W V.omega A)
    (h : ∀ i, V.mem i V.omega → V.sub (V.app W i) (V.app W (V.succ i))) :
    risingStock V W := by
  intro k n E E' a b p
  rw [← map_at m a,← map_at m b]
  have r := (pair_domain m b).1
  obtain ⟨D,t⟩ := V.cut V.omega (push k (push W (V.env (V.app W k))))
    (fun s => V.mem (s 1) (s 0) ∧ ∃ y, V.atPair (s 2) (s 0) y ∧ ¬ V.sub (s 3) y) (by sets16410)
  change ∀ i, V.mem i D ↔ V.mem i V.omega ∧ V.mem k i ∧
    ∃ y, V.atPair W i y ∧ ¬ V.sub (V.app W k) y at t
  by_contra no
  have w := (t _).mpr ⟨r,p,_,(m.2 _ r).2,no⟩
  obtain ⟨i,u,z⟩ := V.laws.foundation _ (nonempty_set w)
  obtain ⟨i₁,i₂,y,g,j⟩ := (t _).mp u
  rw [← map_at m g] at j
  apply j
  rcases omega_split i₁ with rfl|⟨v,vw,rfl⟩
  · exact (V.laws.empty_spec _ i₂).elim
  rcases (V.mem_succ _ _).mp i₂ with m₁|e
  · have a₁ : V.sub (V.app W k) (V.app W v) :=
      Classical.byContradiction fun c => z _ (at_top _ _) ((t _).mpr ⟨vw,m₁,_,(m.2 _ vw).2,c⟩)
    exact fun _ c => h _ vw _ (a₁ _ c)
  rw [e]
  exact h _ vw

end IU13B2.Dyadic.InternalTree.Loom
