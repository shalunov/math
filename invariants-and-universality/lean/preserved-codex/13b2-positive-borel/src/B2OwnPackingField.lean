import B2OwnHeightLong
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


def fieldAt (V : ZFCModel.{0}) : Nat → V.obj → V.obj → Prop
  | 0, z, x => ∃ b, z = V.ordered x b
  | n+1, z, x => ∃ a b, z = V.ordered a b ∧ fieldAt V n b x

theorem fieldAt.definable (V : ZFCModel.{0}) (n i j : Nat) :
    V.D (fun s => fieldAt V n (s i) (s j)) := by
  induction n generalizing i j with
  | zero => simp only [fieldAt]; sets16410
  | succ n ih =>
    simp only [fieldAt]
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    apply ZFCModel.D.both
    · sets16410
    apply ih

def stacked (V : ZFCModel.{0}) (s : Nat → V.obj) : Nat → V.obj → Prop
  | 0, _ => True
  | n+1, z => ∃ b, z = V.ordered (s 0) b ∧ stacked V (fun i => s (i+1)) n b

theorem stacked.field {m i : Nat} (r : stacked V s m z) (p : i < m) :
    fieldAt V i z x ↔ x = s i := by
  induction m generalizing s i z with
  | zero => omega
  | succ m ih =>
    obtain ⟨b,rfl,d⟩ := r
    cases i with
    | zero =>
      simp only [fieldAt]
      exact ⟨fun ⟨_,e⟩ => (ordered_inj e).1.symm,fun eq => ⟨_,by rw [eq]⟩⟩
    | succ i =>
      simp only [fieldAt]
      constructor
      · rintro ⟨a,c,e,l⟩
        obtain ⟨rfl,rfl⟩ := ordered_inj e
        exact (ih d (Nat.lt_of_succ_lt_succ p)).mp l
      intro e
      exact ⟨_,_,rfl,(ih d (Nat.lt_of_succ_lt_succ p)).mpr e⟩

end IU13B2.Dyadic.InternalTree.Loom
