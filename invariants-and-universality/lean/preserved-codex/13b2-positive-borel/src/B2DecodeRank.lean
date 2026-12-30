import B2WideActual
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



theorem levelsOutside (v : levels V θ H) (o : V.Ordinal θ) :
    ¬ V.mem θ (V.app H θ) := by
  intro p
  obtain ⟨D,d⟩ := V.cut (V.succ θ) (V.env H)
    (fun s => ∃ X, V.atPair (s 1) (s 0) X ∧ V.mem (s 0) X) (by sets16410)
  change ∀ i, V.mem i D ↔ V.mem i (V.succ θ) ∧ ∃ X, V.atPair H i X ∧ V.mem i X at d
  have m := v.1.choose_spec
  obtain ⟨i,a,z⟩ := V.laws.foundation _ (nonempty_set ((d _).mpr
    ⟨at_top _ _,_,(m.2 _ (at_top _ _)).2,p⟩))
  obtain ⟨it,X,b,c⟩ := (d _).mp a
  rw [← map_at m b] at c
  obtain ⟨j,j₁,k⟩ := (v.2 _ it _).mp c
  have jt : V.mem j θ := by
    rcases (V.mem_succ _ _).mp it with r|rfl
    · exact o.1 _ r _ j₁
    exact j₁
  exact z _ j₁ ((d _).mpr ⟨below_top jt,_,(m.2 _ (below_top jt)).2,k _ j₁⟩)

theorem levelsHeight (v : levels V θ H) (o : V.Ordinal θ) (p : V.Ordinal a)
    (h : V.mem a (V.app H θ)) : V.mem a θ :=
  (V.ord_compare p o).resolve_left (fun e => levelsOutside v o (rank_subset_mem v h e))

end IU13B2.Dyadic.InternalTree.Loom
