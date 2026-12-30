import B2OwnSliceReal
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


/-- The low pair in slot zero packages the formula and the assignment.
After choosing the true level, its value occupies the otherwise arbitrary
output slot in the restricted truth test. -/
def roomRead : Formula :=
  sharpFEx (sharpFAnd (sharpRename (push 0 (fun n => n+2)) sharpEMLevelSyntax)
    (sharpRename (push 1 (push 0 (fun n => n+3))) (sharpEMCrossPrefix (.mem 2 0))))

theorem markedRoom.frame_read (d : markedRoom V B X s K)
    (o : V.Ordinal i) (a : V.mem i X) (l : relativeLast V (sharpMarkedDefBase V B) i Y)
    (b : Y ≠ V.empty) :
    ∃ R : SharpTruthFrame V Y B, SharpEMFrameAt V (fun z => V.mem z X) s Y B R ∧
      ∀ x, V.mem x X →
      (sharpClassSat V.mem (fun z => V.mem z X) (push x (push i s)) roomRead ↔ V.mem x R.S) := by
  obtain ⟨k,e⟩ := sharp_actual_em_probe_level d.grammar d.domain.tr d.domain.slots d.probe o a l
  obtain ⟨R,r,u,v⟩ := sharp_actual_em_cross_level_frame d.grammar d.domain d.probe o a l b
  refine ⟨R,r,?_⟩
  intro x h
  have eq (y : V.obj) : push y (push x (push i s)) ∘ push 0 (fun n => n+2) = push y (push i s) := by
    funext n
    cases n <;> rfl
  have eq' : push Y (push x (push i s)) ∘ push 1 (push 0 (fun n => n+3)) = push x (push Y s) := by
    funext n
    rcases n with _|_|n <;> rfl
  have test := sharp_actual_em_cross_prefix d.domain k r u v h (.mem 2 0)
  unfold roomRead
  simp only [sharp_sat_exist_class,sharp_sat_and_class,sharp_actual_em_rename_sat,eq]
  constructor
  · rintro ⟨y,m,p,q⟩
    obtain rfl := (e _ m).mp p
    rw [eq'] at q
    exact test.mp q
  intro z
  exact ⟨Y,k,(e _ k).mpr rfl,by rw [eq']; exact test.mpr z⟩

end IU13B2.Dyadic.InternalTree.Loom
