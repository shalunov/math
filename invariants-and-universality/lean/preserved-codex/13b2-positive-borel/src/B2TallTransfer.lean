import B2TallCharts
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


theorem clipLaw.regularAtCard (h : uncountableHeight V η) (v : levels V η H)
    (l : rowLimit V θ L) (s₁ : V.sub (V.app L θ) (V.app H η)) :
    clipLaw V (V.app L θ) V.omega := by
  intro k a o w D _ d K m f _ X _ t
  have r := widthGuard.upAtCard h v o (s₁ _ a) (widthGuard.enlarge l a w _)
  have b := ordinal_in_actual_rank l.ord l.levelsOk (at_top _ _) o a
  obtain ⟨W,p⟩ := l.levelsOk.restrict l.ord b
  rw [l.identify b d,l.levelsOk.agree p l.ord (below_top b) (at_top _ _)] at m ⊢
  exact clipGraph.make r p m t

theorem segmentClip.imageAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentClip V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (segmentClip.ticket V) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D b d
  have l := h.inside v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  change clipLaw V D V.omega
  rw [(h.row v).identify l d,v.agree y h.1.1 (below_top l) (at_top _ _)] at b ⊢
  exact clipLaw.regularAtCard h v (rowLimit.card (stageRegular.rankAtCard h v m o r).1 y a) (v.trans h.1.1 (at_top _ _) _ b)

theorem segmentTrim.imageAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentTrim V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (segmentTrim.ticket V) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D _ d
  have l := h.inside v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  rw [(h.row v).identify l d,v.agree y h.1.1 (below_top l) (at_top _ _)]
  intro K k c f _
  have u := stageRegular.rankAtCard h v m o r
  exact trimOne.regular (rowLimit.card u.1 y a) u k c f

theorem guardLimit.regularAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (r : rowLimit V θ W) (sub : V.sub (V.app W θ) (V.app H κ)) :
    guardLimit V (V.app W θ) V.omega := by
  intro η m o g a z
  have c := widthGuard.upAtCard h v o (sub _ m) (widthGuard.enlarge r m g _)
  exact ⟨_,inaccessible_no_last_rank c _ z,(V.mem_succ _ _).mpr (.inr rfl)⟩

theorem segmentLimit.imageAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentLimit V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (segmentLimit.ticket V) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D b d
  have l := h.inside v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  change guardLimit V D V.omega
  rw [(h.row v).identify l d,v.agree y h.1.1 (below_top l) (at_top _ _)] at b ⊢
  exact guardLimit.regularAtCard h v (rowLimit.card (stageRegular.rankAtCard h v m o r).1 y a) (v.trans h.1.1 (at_top _ _) _ b)

theorem sectionOperations.imageAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    sectionOperations V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (sectionOperations.ticket V) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D _ d
  have l := h.inside v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  rw [(h.row v).identify l d,v.agree y h.1.1 (below_top l) (at_top _ _)]
  exact rowLimit.section (rowLimit.card (stageRegular.rankAtCard h v m o r).1 y a)

theorem segmentSizing.imageAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentSizing V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (segmentSizing.ticket V) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D _ d
  have l := h.inside v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  rw [(h.row v).identify l d,v.agree y h.1.1 (below_top l) (at_top _ _)]
  have u := stageRegular.rankAtCard h v m o r
  have ty := y.trans o (at_top _ _)
  have wy := y.ordinals o (at_top _ _) _ a
  have s := chartSmall.regular a u y
  intro Q _ tq g _ g₀ g₁ t _ t₀
  have q : Count V Q := ⟨_,g₀,(foldInj.iff g₀).mp g₁⟩
  have q₀ := s.contains tq q
  have tm := s.map q q₀.1 t₀ (fun _ z => z)
  exact ⟨foldCount.iff.mpr (s.stageCount ty wy (chartCount.graph q t₀) tm),
    foldCount.iff.mpr (s.stageCount ty wy q q₀.2)⟩

theorem segmentChoice.imageAtCard (φ : Formula) (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentChoice V φ X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (segmentChoice.ticket V φ) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D _ d
  have l := h.inside v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  rw [(h.row v).identify l d,v.agree y h.1.1 (below_top l) (at_top _ _)]
  have c := stageRegular.rankAtCard h v m o r
  have b := rowLimit.card c.1 y a
  exact fun _ z p => ⟨selectAt.regular b c z p φ,packAt.regular b c z p⟩

theorem segmentOperations.imageAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentOperations V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (segmentOperations.ticket V) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D _ d
  have l := h.inside v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  rw [(h.row v).identify l d,v.agree y h.1.1 (below_top l) (at_top _ _)]
  exact restrictionRules.limit (rowLimit.card (stageRegular.rankAtCard h v m o r).1 y a)

theorem segmentSeed.imageAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (e : Elementary V (V.app H κ) X i) (t : V.isTrans X) :
    segmentSeed V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := h.omega v
  rw [← (actual_selected_omega_fixed e f.tx t w).1]
  apply (f.read (segmentSeed.ticket V) (V.env V.omega) (fun _ => w)).mp
  intro θ m o a r D _ d
  have l := h.inside v o m
  obtain ⟨L,y⟩ := v.restrict h.1.1 l
  rw [(h.row v).identify l d,v.agree y h.1.1 (below_top l) (at_top _ _)]
  exact seedGenerators.limit (rowLimit.card (stageRegular.rankAtCard h v m o r).1 y a)

end IU13B2.Dyadic.InternalTree.Loom
