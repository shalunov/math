import B2ShiftGraphImage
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

/-- Descend through an elementary map once the actual range
    inclusion has been proved, with all arities internal to V. -/
theorem shiftCancel (p : Elementary V A X i) (r : Elementary V B X j)
    (land : ∀ x, V.mem x A → ∃ y, V.mem y B ∧ V.app i x = V.app j y) :
    ∃ k, Elementary V A B k ∧ ∀ x, V.mem x A → V.app i x = V.app j (V.app k x) := by
  obtain ⟨P,rel⟩ := V.relate A B (push i (V.env j))
    (fun s => ∃ z, V.atPair (s 2) (s 0) z ∧ V.atPair (s 3) (s 1) z) (by sets16410)
  change V.Rel A B P (fun x y => ∃ z, V.atPair i x z ∧ V.atPair j y z) at rel
  obtain ⟨k,km,read⟩ := select rel (by
    intro x m
    obtain ⟨y,v,g⟩ := land _ m
    exact ⟨y,v,_,(p.1.2 _ m).2,g.symm ▸ (r.1.2 _ v).2⟩)
  have square x (m : V.mem x A) : V.app i x = V.app j (V.app k x) := by
    obtain ⟨z,g,h⟩ := read _ m
    exact (map_at p.1 g).trans (map_at r.1 h).symm
  refine ⟨k,⟨km,?_,?_⟩,square⟩
  · intro x y m d eq
    exact p.2.1 x y m d ((square _ m).trans ((congrArg (V.app j) eq).trans (square _ d).symm))
  intro n nw U Z cu cz D E le s t su tz mt
  obtain ⟨H,ch⟩ := V.map_space n X
  obtain ⟨C,l,v⟩ := least_closed_factors cu ch cz le
  obtain ⟨w,wm,pull⟩ := actual_seed_pull_function ((cz _).mp tz) r.1
  have wh := (ch _).mpr wm
  have z a (m : V.mem a n) : V.app w a = V.app j (V.app t a) := seed_pull_function_read ((cz _).mp tz) r.1 wm pull m
  have m (a) (an : V.mem a n) : V.app w a = V.app i (V.app s a) := by
    rw [z _ an,mt _ an,← square _ (((cu _).mp su).2 _ an).1]
  have rev : ∀ G, Closed V n B X Z H G → V.atPair G E C := by
    intro G cg
    obtain ⟨_,c,sw⟩ := actual_closed_relation_swap cg
    exact (sw _ _).mp (v _ c)
  exact (p.2.2 _ nw _ _ cu ch _ _ l _ _ su wh m).trans
    (r.2.2 _ nw _ _ cz ch _ _ rev _ _ tz wh z).symm

end IU13B2.Dyadic.InternalTree.Loom
