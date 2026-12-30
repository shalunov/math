import B2OwnFormulaCollect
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

def deskRoute (V : ZFCModel.{0}) (D i e j : V.obj) :=
  ∀ z, V.mem z D → ∃ a b, V.atPair i z a ∧ V.atPair e a b ∧ V.atPair j z b

theorem deskRoute.form (V : ZFCModel.{0}) (d i e j : Nat) :
    V.D (fun s => deskRoute V (s d) (s i) (s e) (s j)) := by
  unfold deskRoute
  sets16410

theorem deskRoute.read (m : V.Map i D X) (n : V.Map e X Y) (h : V.Map j D Y) :
    deskRoute V D i e j ↔ ∀ z, V.mem z D → V.app j z = V.app e (V.app i z) := by
  constructor
  · intro k z w
    obtain ⟨a,b,r,s,t⟩ := k _ w
    rw [map_at h t,map_at m r,map_at n s]
  intro k z w
  have u := (h.2 _ w).2
  rw [k _ w] at u
  exact ⟨_,_,(m.2 _ w).2,(n.2 _ (m.2 _ w).1).2,u⟩

theorem deskRoute.previous (r : arenaSetup a₂ D i J K F A f)
    (s : turnState.live a₂ D J s₂) (m : V.mem p s₂.n)
    (e : V.app s₂.R p = historyRow V B k u w ℓ) :
    V.Map k D B ∧ V.mem u B := by
  obtain ⟨_,_,_,_,_,_,_,a,_,_,_,h⟩ := pathNow.prior s _ m
  obtain ⟨l,y,z,_⟩ := historyRow.inj (e.symm.trans a)
  rw [l,y,z]
  have t := h.odd.path.target
  have q := t _ (h.odd.path.arrow.1.2 _ r.data.rows).1 _ h.line.1
  exact ⟨h.odd.path.arrow.1,
    (sharp_ambient_ordered_mem_fields t (sharp_ambient_ordered_mem_fields t q).1).1⟩

end IU13B2.Dyadic.InternalTree.Loom
