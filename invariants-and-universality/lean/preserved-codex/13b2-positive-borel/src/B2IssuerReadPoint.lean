import B2IssuerForcedPoint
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

/-- Read a point from the old short arrow alone. The empty set is
    the sentinel when no ordinal in the target is moved upward. -/
def firstMovedOrdinal (V : ZFCModel.{0}) (D κ : V.obj) :=
  V.Ordinal κ ∧ (∀ x, V.Ordinal x → V.mem x D → ¬ V.mem x κ) ∧
    (V.mem κ D ∨ (κ = V.empty ∧ ∀ x, V.Ordinal x → ¬ V.mem x D))

theorem readFirstMoved (V : ZFCModel.{0}) (D : V.obj) :
    ∃ κ, firstMovedOrdinal V D κ := by
  by_cases h : ∃ x, V.Ordinal x ∧ V.mem x D
  · obtain ⟨a,oa,d⟩ := h
    obtain ⟨C,c⟩ := V.cut D (V.env (V.succ a)) (fun s => V.mem (s 0) (s 1)) (by sets16410)
    change ∀ x, V.mem x C ↔ V.mem x D ∧ V.mem x (V.succ a) at c
    obtain ⟨x,xC,r⟩ := V.laws.foundation _ (nonempty_set ((c _).mpr ⟨d,at_top _ _⟩))
    obtain ⟨q,t⟩ := (c _).mp xC
    have p := ordinal_succ_native oa
    exact ⟨x,ord_mem p t,fun y _ e l => r _ l ((c _).mpr ⟨e,p.1 _ t _ l⟩),.inl q⟩
  have none (x) (o : V.Ordinal x) (m : V.mem x D) := h ⟨x,o,m⟩
  exact ⟨V.empty,ord_mem V.omega_ord V.laws.infinity.1.1,fun x o m => (none x o m).elim,
    .inr ⟨rfl,none⟩⟩

theorem firstMovedOrdinal.read (h : firstMovedOrdinal V D κ) (o : V.Ordinal ν)
    (m : V.mem ν D) (l : ∀ x, V.mem x ν → ¬ V.mem x D) : ν = κ := by
  have k := h.2.2.resolve_right (fun z => z.2 _ o m)
  apply V.laws.ext
  exact fun x => ⟨(ord_compare h.1 o).resolve_right (fun e => l _ e k) x,
    (ord_compare o h.1).resolve_right (h.2.1 _ o m) x⟩


end IU13B2.Dyadic.InternalTree.Loom
