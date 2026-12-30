import B2TraceTypeIssuer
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


variable {M₀ g₀ : V.obj}
theorem localMove.trimmed
    (r : localMove V δ a₀.H Z μ ℓ θ R M₀ g₀ (V.app a₀.H η))
    (l : Woodin V δ) (a : Inaccessible V η) (ed : V.mem η δ)
    (me : V.mem μ η) (el : V.mem η ℓ) (z : Inaccessible V ℓ)
    (u : ampleCarrier V δ a₀.H X) (s : stageTower V X) :
    ∃ T i, rootedAction r X T i ∧ cutStep V X X T i ℓ (fun x => x = η) := by
  have ld := r.issuer.ellδ
  obtain ⟨σ,ls,sd,big,_⟩ := a₀.highCover l ld
  have es := big.1.1.1 _ ls _ el
  have v := a₀.levelsOk
  have o := l.1.1.1
  have x : V.mem (V.app a₀.H η) (V.app a₀.H σ) :=
    (v.2 _ (below_top sd) _).mpr ⟨_,es,fun _ h => h⟩
  obtain ⟨t,d⟩ := r.enlarge x (column_level v sd) (v.trans o (below_top sd))
  obtain ⟨T,i,L,q,c,y,_⟩ := t.largeStep big sd ls z u s
  obtain ⟨H₁,v₁⟩ := v.restrict o sd
  obtain ⟨H₂,v₂⟩ := v.restrict o ed
  have b := v.agree v₁ o (below_top sd) (at_top _ _)
  have e := v.agree v₂ o (below_top ed) (at_top _ _)
  have cut := d.issuedCut big v₁ b a v₂ e me
  have through := y.through cut x
  have br := (t.calibration big v₁ b ls).bridge
  have sm := cut.bridge (t.ownedCarrier big v₁ b ls) a v₂ e me
    br.unary br.binary br.first br.second br.cover
  have k : lowCopy V (V.app a₀.H η) r.T r.f μ ℓ t.I t.K t.Z t.V₀ t.E₁ t.E₂ r.W₀ r.q :=
    ⟨c.owns.less,z.1.1,c.owns.labels,c.owns.tuples,sm,cut.classes,cut.fixes,cut.jump,cut.span⟩
  have n := k.rank l.1 v ld (column_level v ed)
  have m := (c.arrow.1.2 _ (u.contains _ (column_level v sd))).1
  rw [← y.image] at m
  have rise := t.raisedLevel big v₁ b ls z s c m
  exact ⟨_,_,⟨_,_,_,_,_,_,_,_,c,d.labels,d.alphabet,d.unary,d.binary,through⟩,
    μ,η,_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,through,sm,u.contains _ (column_level v ed),
    u.contains _ (v.ordinals o (at_top _ _) _ ed),stageLevel.inLarger l.1 v ed u.contains,
    a.1.1,widthGuard.down a _,me,rfl,u.contains _ r.small,
    u.contains _ (n _ (by simp [lowData])),c.owns.width,c.owns.unary.output,z.1.1,
    widthGuard.down z _,u.contains _ (column_level v ld),
    stageLevel.inLarger l.1 v ld u.contains,rise.1,rise.2⟩

end IU13B2.Dyadic.InternalTree.Loom
