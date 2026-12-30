import B2OwnMenuExtend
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {MM : a₀.ext.obj}

/-- Descent for the actual first-rank book, with the two extra
    comparison tests and the legal replies on both visible inputs. -/
theorem menuTrack.descent (t : menuTrack a₀ S₁ S₂ d Q xx yy RR PP II JJ MM)
    (sy : roundCodes G a₀.H κ c Z₂ q Z₀ G₁ W₁ Z₁)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (menu : letterMenu G a₀ c q Z₀ ρ K L j S₁ S₂) (rd : V.mem ρ δ) (kr : V.mem κ ρ)
    (tree : levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)) :
    ∃ U T, finiteChallenge a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)
      RR a₀.F PP II (a₀.emb.j d) U (a₀.emb.j (V.succ j)) T ∧
      ¬ ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy := by
  have ledger := t.ledger l d₀
  obtain ⟨U,T,u⟩ := visibleColumns.make (a₀.emb.j ξ) yy (a₀.emb.j B) (a₀.emb.j (V.succ j))
    (a₀.emb.j K) (a₀.emb.j L) a₀.table.1 t.indices t.replies
  have a : finiteChallenge a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)
      RR a₀.F PP II (a₀.emb.j d) U (a₀.emb.j (V.succ j)) T := by
    refine ⟨⟨_,(sectionLevels.read _ _ _ _).1⟩,tree,fun _ => t.initial menu h.book u,?_,?_⟩
    · exact fun _ _ _ _ => h.shrinkEntry l d₀ ledger u
    exact fun _ _ _ _ _ w v e n b' r _ => t.extendLetter sy h l d₀ menu rd kr u w v e n b' r
  exact ⟨_,_,a,fun v => a.avoid ledger.run a₀.table.1 (sectionLevels.passes.mpr v)⟩

end IU13B2.Dyadic.InternalTree.Loom
