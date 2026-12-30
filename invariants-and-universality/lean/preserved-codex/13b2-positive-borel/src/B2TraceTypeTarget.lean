import B2TraceTypeTrim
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


/-- The issued arrow on the full source carries the selected
    answer's test even when the requested width exceeds μ. -/
theorem elasticReply.raise
    (r : elasticReply G a₀ X τ W A f j μ Y c Z)
    (l : Woodin V δ) (base : playBase G δ (V.ordered X f) τ W A)
    (oj : V.Ordinal j) (tj : V.mem τ j) (lim : firstArenaRank V X δ τ)
    (nd : V.mem ν δ) (fw : V.sub f w)
    (entry : V.mem (V.ordered n (V.ordered u (V.ordered v w))) X)
    (t : rankFragment V V.omega V.empty δ a₀.H G.C (V.app W τ) A X w ν N j (V.succ j))
    (a : Inaccessible V η) (ed : V.mem η δ) (me : V.mem μ η) (y : V.mem Y (V.app a₀.H η))
    (h : ampleCarrier V δ a₀.H U) (s : stageTower V U) (d : V.mem δ U) (lower : V.mem k δ) :
    ∃ χ z ℓ T i, futureCell G a₀.H ν N χ z ∧ V.mem ν χ ∧ V.mem χ ℓ ∧ V.mem k ℓ ∧
      Inaccessible V ℓ ∧ V.mem ℓ δ ∧ cutStep V U U T i ℓ (fun x => x = η) ∧
      V.app i δ = δ ∧ V.mem ν (V.app i μ) ∧ V.mem (V.app i μ) δ ∧ V.atPair (V.app i Y) c z := by
  have o := l.1.1.1
  have p := a₀.levelsOk
  obtain ⟨χ,g,cd,b,inc,_⟩ := a₀.highRank l (p.ordinals o (at_top _ _) _ nd) ed
  have nc := ordinal_in_actual_rank o p (below_top cd) (ord_mem o nd) inc
  obtain ⟨z,cell⟩ := futureCell.make G l.1 p g cd nc N
  obtain ⟨ℓ,q,ld,cl,ki,_⟩ := a₀.highRank l (p.ordinals o (at_top _ _) _ lower) cd
  have kl := ordinal_in_actual_rank o p (below_top ld) (ord_mem o lower) ki
  have el := q.1.1.1 _ cl _ b
  obtain ⟨R,M₀,g₀,⟨m⟩⟩ := r.issuer l.1 ed me ld (q.1.1.1 _ el _ me)
    (ordinal_succ_native o) (at_top _ _)
  have hit := r.shortTest l.1 base oj tj lim cell fw entry t m a ed me y q cl
  obtain ⟨T,i,act,step⟩ := m.trimmed l a ed me el q h s
  obtain ⟨_,_,_,_,_,_,_,_,arr,_,_,_,_,cut⟩ := act
  rw [cut.restriction _ y] at hit
  have fix := step.keepsHigh h s ld d (by rintro _ rfl; exact ed)
  exact ⟨χ,z,ℓ,T,i,cell,nc,cl,kl,q,ld,step,fix.1,arr.jump _ (q.1.1.1 _ cl _ nc),
    fix.2 _ r.law.1,hit⟩

end IU13B2.Dyadic.InternalTree.Loom
