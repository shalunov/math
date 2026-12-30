import B2DistantOriginal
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


variable {m₂ p₂ k₂ n₂ u₂ v₂ N₂ : V.obj}
theorem storedCut.request
    (path : storedCut V D T i' δ a₀.H κ η) (k : Inaccessible V κ) (mb : V.mem μ η)
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (sym : entrySymbol G c)
    (kd : V.mem K D) (ld : V.mem L D)
    (fc : fullSymbol G Z₂) (kμ : V.mem κ μ) (hit : V.atPair U μ Y)
    (row : highRow G a₀ d X f τ W A₀ j i L β μ Y)
    (pr : proposedWord V T (readKit G) c m₂ ν p₂ k₂ n₂ u₂ v₂ N₂)
    (old : V.atPair (V.app i' L) (V.ordered x (V.ordered μ Y)) α)
    (fw : V.sub x y) (tag : V.atPair (V.app i' K) (V.ordered y m₂) α) :
    ∃ χ, V.mem χ δ ∧ ∃ z, V.mem z T ∧
      letterRequest V T (readKit G) c m₂ ν p₂ k₂ n₂ u₂ v₂ N₂ χ z ∧ stretches V T δ V.omega μ Y Z₂ χ z := by
  have arr := path.path
  have wide := arr.root
  have hd := arr.height
  have keep := arr.fixed
  have v := a₀.levelsOk
  have md := l.1.1.1.1 _ path.small _ path.below
  obtain ⟨H₁,v₁⟩ := v.restrict l.1.1.1 md
  have e := v.agree v₁ l.1.1.1 (below_top md) (at_top _ _)
  have p₁ := readKit.low G (rowLimit.card k.1 v₁ k.2.1)
  have e₁ := v₁.trans k.1.1 (at_top _ _) _ (column_codes G k v₁) _ sym.1
  have s : V.sub (V.app H₁ κ) D := e ▸ arr.source _ (wide.contains _ (column_level v md))
  have fix := path.low k
  rw [e] at fix
  obtain ⟨q,q₀⟩ := bendSymbol.existsCode G
  have c₂ := v₁.trans k.1.1 (at_top _ _) _ (column_codes G k v₁) _ fc.1
  have co := v₁.trans k.1.1 (at_top _ _) _ (column_codes G k v₁) _ q₀.1
  obtain ⟨Z₀,m₀,y,args⟩ := bendArgs.small k v₁ c₂
  have prev := h.coversOccurrences l sym fc q₀ args wide.contains arr.source
  have now := prev.shift arr.arrow arr.source arr.target (fun n => s _ (p₁ n))
    (fun n => fix _ (p₁ n)) hd kd ld (s _ e₁) (s _ c₂) (s _ co) (s _ y)
  rw [keep,fix _ e₁,fix _ c₂,fix _ co,fix _ y] at now
  rw [← e] at m₀
  have table := fixedMapUp (v.mono l.1.1.1 (below_top row.large) kμ) m₀
  obtain ⟨ad,lev⟩ := path.childLevel mb
  have ws := arr.source _ arr.height _ l.1.2.1
  have om : V.mem V.omega T := (actual_selected_omega_fixed arr.arrow arr.source arr.target ws).1 ▸
    (arr.arrow.1.2 _ ws).1
  exact now.receive arr.target (arr.arrow.1.2 _ kd).1 om (arr.arrow.1.2 _ ld).1
    row.large ad lev table (bank.storeAt h l.1 hit row fc q₀ table args) old pr fw tag

end IU13B2.Dyadic.InternalTree.Loom
