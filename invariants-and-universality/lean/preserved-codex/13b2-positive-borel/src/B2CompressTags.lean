import B2FullMarkChronology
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



def diagramTag (V : ZFCModel.{0}) (i : V.obj) := V.singleton (V.succ i)

theorem diagramTag.only : V.mem x (diagramTag V i) ↔ x = V.succ i :=
  (V.laws.pair_spec _ _ _).trans ⟨fun h => h.elim id id,Or.inl⟩

theorem diagramTag.bad (V : ZFCModel.{0}) (i : V.obj) :
    ¬ V.Ordinal (diagramTag V i) := by
  intro h
  have e := diagramTag.only.mp (h.1 _ (diagramTag.only.mpr rfl) i (at_top V i))
  have k := at_top V i
  rw [← e] at k
  exact InternalTree.not_self k

theorem diagramTag.inside (o : V.Ordinal β) (u : V.mem i β) :
    V.mem (diagramTag V i) (V.power (V.succ β)) := by
  apply (V.laws.power_spec _ _).mpr
  intro x a
  rw [diagramTag.only.mp a]
  rcases ord_compare (sharp_succ_ordinal (ord_mem o u)) o with k | k
  · exact (V.mem_succ _ _).mpr (.inr (V.laws.ext _ _ fun z =>
      ⟨fun m => ((V.mem_succ _ _).mp m).elim (o.1 _ u z) (fun e => e.symm ▸ u),k z⟩))
  exact below_top k

theorem diagramTag.strict (o : V.Ordinal β) (u : V.mem i β) (v : V.mem j β)
    (e : V.succ i = V.succ j) : i = j := by
  rcases o.2.2 _ _ u v with eq | m | m
  · exact eq
  · have r : V.mem j (V.succ i) := e.symm ▸ at_top V j
    exact ((V.mem_succ _ _).mp r).elim (fun k => (not_self (o.2.1 _ u _ k _ m)).elim) Eq.symm
  have r : V.mem i (V.succ j) := e ▸ at_top V i
  exact ((V.mem_succ _ _).mp r).elim (fun k => (not_self (o.2.1 _ v _ k _ m)).elim) id


end IU13B2.Dyadic.InternalTree.Loom
