import B2OwnStepRequest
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


variable {m₂ p₂ k₂ n₂ u₂ v₂ N₂ X₁ f₁ j₁ c₁ B' : V.obj}
theorem storedCut.readChild {r : V.obj → Prop}
    (p : storedCut V D T i' δ a₀.H κ ρ) (p' : storedCut V D X j δ a₀.H κ ρ)
    (h : firstBook G a₀ X₁ ξ γ H A' j₁ i τ W A₀ B₀ β B' K L Q)
    (c : chartLists V D) (l : Woodin V δ)
    (same : sharedRank V X T ℓ) (b : Inaccessible V ℓ) (ld : V.mem ℓ δ) (el : V.mem η ℓ)
    (x : widthGuard V X V.omega η) (m : V.mem A X) (u : stageLevel V X η A)
    (me : V.mem μ η) (iy : V.mem Y A)
    (ok : r η)
    (kit : Inaccessible V κ) (km : V.mem κ μ) (bound : V.mem θ δ)
    (sym : entrySymbol G c₁) (test : nextSymbol G Z₂)
    (xd : V.mem X₁ D) (yd : V.mem ξ D) (kd : V.mem K D) (jd : V.mem j₁ D)
    (ld₀ : V.mem L D) (fc : fullSymbol G Z₂) (q₀ : bendSymbol G q)
    (args : bendArgs V Z₀ Z₂) (stock : V.mem Z₀ (V.app a₀.H κ)) (table : V.Map Z₀ V.omega (V.app a₀.H κ))
    (stored : V.atPair Y q Z₀)
    (tree : ∀ a b, V.sub a V.omega → V.sub b V.omega → levelTree V ξ (sectionLevels V X₁ a b))
    (entry : V.atPair (V.app j L) (V.ordered f₁ (V.ordered μ Y)) (V.app j j₁))
    (pr : proposedWord V T (readKit G) c₁ m₂ ν p₂ k₂ n₂ u₂ v₂ N₂)
    (old : V.atPair (V.app i' L) (V.ordered Z' (V.ordered μ Y)) α)
    (fw : V.sub Z' R') (tag : V.atPair (V.app i' K) (V.ordered R' m₂) α) :
    ∃ w B f k, V.mem ℓ w ∧ V.mem θ w ∧ V.mem ν w ∧ V.mem w δ ∧ Inaccessible V w ∧
      widthStep V X T B f w r ∧ sharedRank V T B w ∧
      (∀ x, V.mem x μ → V.app f x = x) ∧ V.sub w (V.app f μ) ∧
      V.mem (V.app f μ) δ ∧ upperPath V D B k δ a₀.H ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      reachedWord V B (V.app k X₁) (V.app k ξ) (V.app k K) (V.app f f₁) (V.app k j₁) m₂ k₂ u₂ v₂ := by
  have book := p'.bookResumeAt kit h sym test xd yd kd ld₀ jd tree
  obtain ⟨fx,rule⟩ := book.use p'.path.target (p'.path.arrow.1.2 _ ld₀).1 entry
  have md := l.1.1.1.1 _ ld _ (b.1.1.1 _ el _ me)
  obtain ⟨χ,cd,z,_,letter,req⟩ :=
    p.localRequest kit h l sym fc q₀ args stock table kd ld₀ md km stored pr old fw tag
  obtain ⟨σ,_,sd,ls,iρ,_⟩ := a₀.highRank l
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ bound) ld
  have rs := ordinal_in_actual_rank l.1.1.1 a₀.levelsOk (below_top sd) (ord_mem l.1.1.1 bound) iρ
  obtain ⟨w,hw,wd,sw,iχ,_⟩ := a₀.highRank l
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ cd) sd
  have lw := hw.1.1.1 _ sw _ ls
  have cw := ordinal_in_actual_rank l.1.1.1 a₀.levelsOk (below_top wd) (ord_mem l.1.1.1 cd) iχ
  obtain ⟨B,f,k,act⟩ := p.path.readLater p'.path c l same b ld el x m u req me iy lw wd cw hw
    ok kit km (p'.childLevel p'.below).1 sym test xd yd kd jd fx rule letter
  exact ⟨w,B,f,k,lw,hw.1.1.1 _ sw _ rs,hw.1.1.1 _ cw _ letter.2.1.1,wd,hw,act⟩


end IU13B2.Dyadic.InternalTree.Loom
