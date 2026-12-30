import B2SectionLocalNarrow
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


structure rankFloor (V : ZFCModel.{0}) (κ H ν : V.obj) : Prop where
  high : Inaccessible V κ
  levelsOk : levels V κ H
  low : Inaccessible V ν
  below : V.mem ν κ
  least : ∀ u, V.mem u ν → ¬ Inaccessible V u

theorem rankFloor.inside (r : rankFloor V κ H ν)
    (t : V.isTrans X) (s' : V.sub (V.app H ν) X)
    (o : V.Ordinal η) (w : widthGuard V X V.omega η) (l : stageLevel V X η A) :
    V.sub (V.app H ν) A := by
  have z := r.high.1.1
  have b := r.below
  have v := r.levelsOk
  have h := r.low
  by_cases p : V.mem ν η
  · exact l.includeRank o p s' v z b
  by_cases m : ν = η
  · subst η
    rw [l.agrees t s' v z b]
    exact fun _ y => y
  have q : V.mem η ν := by
    rcases V.ord_compare o h.1.1 with x|x
    · have e := (V.ord_compare h.1.1 o).resolve_right p
      exact (m (V.laws.ext _ _ (fun _ => ⟨x _,e _⟩))).elim
    exact x
  obtain ⟨W,v₀⟩ := v.restrict z b
  rw [v.agree v₀ z (below_top b) (at_top _ _)] at s'
  have g : widthGuard V (V.app W ν) V.omega η := ⟨w.1,fun _ a =>
    ⟨fun _ u => (w.2 _ a).1 _ (s' _ u),
      fun _ y p _ u => (w.2 _ a).2 _ (s' _ y) p _ (s' _ u)⟩⟩
  exact (r.least _ q (widthGuard.up h v₀ o
    (v₀.ordinals h.1.1 (at_top _ _) _ q) g)).elim

end IU13B2.Dyadic.InternalTree.Loom
