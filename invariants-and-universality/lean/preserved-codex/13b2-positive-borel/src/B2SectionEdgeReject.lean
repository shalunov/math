import B2SectionEdgeClip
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


variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V (V.app H ν) Q D R W I J k m j X Y u v₀ c e)
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')
include s₃ st n₀ sp in
theorem stagePreparation.relativeImpossible
    (rf : rankFloor V κ H ν) (x : V.app L V.empty = V.app H κ)
    (o : V.Ordinal β) (bw : V.mem V.omega β)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e J'))
    (a₀' : V.mem (V.app e J') A)
    (wo : V.Ordinal (V.app e ℓ)) (ww : widthGuard V (V.app L m) V.omega (V.app e ℓ))
    (bn : V.mem (V.app e ℓ) (V.app α n))
    (om : V.mem E (V.app L m)) (lm : stageLevel V (V.app L m) (V.app e ℓ) E)
    (on₀ : V.mem E (V.app L n)) (ln : stageLevel V (V.app L n) (V.app e ℓ) E)
    (wh : V.atPair W m E) : False := by
  have h := rf.high
  have v := rf.levelsOk
  obtain ⟨ol,wg,Z₀,z₀,low,z,inside,lb⟩ := s₃.relativeSupport st n₀ sp h v x o bw wo ww bn om lm on₀ ln
  obtain ⟨cover,Z,t,d₁,tm⟩ := s₃.localSection st n₀ sp rf x o bw d a₀' ol wg z₀ low inside lb
  have sub : V.sub (V.app H ν) B := fun _ m => sp.record.core.target _ inside _ (cover _ m)
  have chart := s₃.localCount st n₀ sp rf x o bw sub d₁ tm
  obtain ⟨l,st'⟩ := s₃.localTransfer st sp h v x o bw ol
  have z₁ := s₃.segmentClosureAt h v x bw st.earlier
  have wg' := sp.relativeWidth (st.first.regular z₁).1
    (st.first.limitAt (s₃.limitAt h v x o bw st.earlier) z₁.1) ol wg
  have r := (sp.after _ sp.record.core.width).2
  obtain ⟨q₁,m₁⟩ := sp.after _ inside
  have re := m₁.trans z
  subst n
  have nw := V.laws.infinity.1.2 _ st.index
  have qr := s₃.margin h v x o bw st.earlier nw st.pred.1 st.arrow
  have lv := s₃.firstRank h v x o bw st.earlier nw st.pred.1 st.arrow bn wo on₀ ln
  have qm := (qr.agree bn wo lv.1 lv.2).2.2.1
  have km := qr.level.ordinalSub qr.ord qr.trans qr.height _ bn
  obtain ⟨Y',U',E',drop,t,cv,pt⟩ := d₁.dropChart qr.small sp.selected.high sp.span.returnMap
    chart l ol wg' (by rw [r]; exact km) q₁ (by rw [re];exact qm)
    (by rw [r,re];exact lv.2) st'
  apply st.blocked _ _ _ _ drop (fun _ a => cv _ (cover _ a)) t wh
  intro u' y' um ym uv
  have g := st.second
  rw [← map_at g.lift.1 uv,← z] at ym
  have v₁ := (g.lift.mem_iff um z₀).mp ym
  have v₂ := sp.record.core.target _ inside _ v₁
  refine ⟨cv _ v₁,?_⟩
  rw [← map_at g.lift.1 uv,← (sp.after _ v₂).2,← pt _ v₁]
  exact (t.lift.1.2 _ (cv _ v₁)).2

end IU13B2.Dyadic.InternalTree.Loom
