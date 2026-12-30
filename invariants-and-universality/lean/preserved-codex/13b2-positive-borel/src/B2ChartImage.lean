import B2ChartCoherent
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


/-- The index set is fixed pointwise. The values may move. -/
theorem chartGraphImage (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (g : V.mem f X) (u : V.mem D X) (d : V.app j D = D)
    (z : ∀ i, V.mem i D → V.app j i = i)
    (s : ∀ t, V.mem t f → ∃ i y, V.mem i D ∧ t = V.ordered i y)
    (l : ∀ i x y, V.atPair f i x → V.atPair f i y → x = y)
    (t : V.obj) (m : V.mem t (V.app j f)) :
    ∃ i y, V.atPair f i y ∧ t = V.ordered i (V.app j y) := by
  have q : tupleShape V X f D := by
    intro t tx p
    obtain ⟨i,y,r,rfl⟩ := s _ p
    have v := a _ u _ r
    have w := Emb.edge_mem a g p
    exact ⟨i,v,r,y,w,(ordered_in_iff a tx v w).mpr rfl⟩
  have h : tupleShape V Y (V.app j f) (V.app j D) :=
    (e.transfer3 (tupleShape.form V) g u g).mp q
  rw [d] at h
  have ty := b _ (e.1.2 _ g).1 _ m
  obtain ⟨i,v,r,y,w,p⟩ := h t ty m
  have eq := (ordered_in_iff b ty v w).mp p
  subst t
  have ix := a _ u _ r
  have n : V.atPair (V.app j f) (V.app j i) y := by rwa [z i r]
  have adm : Adm V (fun Z s => ∃ x, V.mem x Z ∧ graphIn V Z (s 0) (s 1) x) :=
    (graphIn_adm V 0 1 3 (by decide) (by decide) (by decide)).some 3
  obtain ⟨x,x₁,x₂⟩ := (e.transfer3 adm g ix g).mpr
    ⟨y,w,(graphIn_iff b (e.1.2 _ g).1 (e.1.2 _ ix).1 w).mpr n⟩
  have x₃ := (graphIn_iff a g ix x₁).mp x₂
  have y₁ := actual_aligned_unique_at e a b g ix x₁ (fun _ t => l _ _ _ t x₃) _ w n
  exact ⟨i,x,x₃,by rw [y₁]⟩


end IU13B2.Dyadic.InternalTree.Loom
