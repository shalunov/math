import B2DistantTransfer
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
theorem storedCut.restore
    (path : storedCut V D T i' δ a₀.H κ η) (l : Woodin V δ)
    (ch : chartLists V D) (mb : V.mem μ η) (el : V.mem η ℓ) (ld : V.mem ℓ δ)
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (hbook : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (row : highRow G a₀ d X f τ W A₀ j i L β μ Y)
    (sym : entrySymbol G c)
    (iy : V.mem Y (V.app a₀.H η))
    (xd : V.mem X D) (wd₀ : V.mem ξ D) (kd : V.mem K D) (fd : V.mem f D) (jd : V.mem j D)
    (tree : ∀ a b, V.sub a V.omega → V.sub b V.omega →
      levelTree V ξ (sectionLevels V X a b))
    (req : letterRequest V T (readKit G) c m₂ ν p₂ k₂ n₂ u₂ v₂ N₂ χ z)
    (z₁ : stretches V T δ V.omega μ Y Z₂ χ z)
    (lw : V.mem ℓ w) (wd : V.mem w δ) (cw : V.mem χ w) (hw : Inaccessible V w) :
    ∃ S j', cutStep V D T S j' w (fun x => V.mem x ℓ) ∧
      upperPath V D S j' δ a₀.H ∧ V.sub w (V.app j' μ) ∧ V.mem (V.app j' μ) δ ∧
      reachedWord V S (V.app j' X) (V.app j' ξ) (V.app j' K) (V.app j' f)
        (V.app j' j) m₂ k₂ u₂ v₂ := by
  obtain ⟨S,j',step,ans,fixed,rise,bound,cl,E,L',p',edge⟩ :=
    path.transfer l ch mb el ld iy z₁ lw wd cw hw
  have arr := path.path
  have wide := arr.root
  have hd := arr.height
  have tower := arr.levelsIn
  have st := arr.segments
  have st₁ := arr.tower.2
  have o := l.1.1.1
  have a := a₀.levelsOk
  have low := wide.contains _ (rank_omega_mem l.1 a)
  have child : upperPath V D S j' δ a₀.H :=
    ⟨wide,arr.source,edge.1.target,edge.1.arrow,hd,fixed,tower,st,cl⟩
  have new := step.requestAcross req tower st₁ st arr.target cw hw low
  have rule := hbook.resumeRule l.1 sym bank row wide arr.source xd kd tree
  obtain ⟨H₁,v₁⟩ := a.restrict o row.large
  have eq := a.agree v₁ o (below_top row.large) (at_top _ _)
  have sm := arr.source _ hd _ row.large
  have y := arr.source _ (wide.contains _ (column_level a path.small)) _ iy
  have sub : V.sub (V.app H₁ μ) D := by
    rw [← eq]
    exact arr.source _ (wide.contains _ (column_level a row.large))
  have fx := edge.fixedColumn a o path.small mb (row.inaccessible l.1)
  rw [eq] at fx
  exact ⟨S,j',step,child,rise,bound,rule.through edge.1.arrow arr.source edge.1.target
    (row.inaccessible l.1) v₁ sub fx sym bank.test xd wd₀ kd fd jd sm y new ans (rise _ cw)⟩

end IU13B2.Dyadic.InternalTree.Loom
