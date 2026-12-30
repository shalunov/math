import B2ReturnOpening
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


/-- The strength for the actual enumeration ensures that the earlier
    addresses cover the *entire* rank, with no standardness proviso. -/
def fullAddresses (a : actualAlphabet V δ) (ℓ : V.obj) :=
  ∀ x, V.mem x (V.app a.H ℓ) → ∃ i, V.mem i ℓ ∧ V.atPair a.ρ i x ∧
    V.mem (V.ordered i x) (V.app a.H ℓ)

theorem actualAlphabet.addresses (a : actualAlphabet V δ) (l : Inaccessible V δ)
    (h : Inaccessible V ℓ) (y : V.mem ℓ δ) (ss : StrongBelow V δ a.ρ ℓ) :
    fullAddresses a ℓ := by
  have v := a.levelsOk
  have o := l.1.1
  have sm := enum_subset l v a.rankMap
  obtain ⟨L,p⟩ := v.restrict o y
  have m := v.agree p o (below_top y) (at_top _ _)
  intro x hx
  obtain ⟨i,r,g⟩ := a.onto _ (v.mono o (at_top _ _) y _ hx)
  have t : V.atPair a.ρ i x := g ▸ (a.rankMap.2 _ r).2
  obtain ⟨d,e,b⟩ := (v.2 _ (at_top _ _) _).mp (sm _ t)
  have d' := inaccessible_no_last_rank l _ e
  have z := (v.2 _ (below_top d') _).mpr ⟨_,at_top _ _,b⟩
  obtain ⟨ν,nd,lv,iv,u⟩ : ∃ ν, V.mem ν δ ∧ V.mem ℓ ν ∧ V.mem i ν ∧
      V.mem (V.ordered i x) (V.app a.H ν) := by
    have it := ordinal_in_actual_rank o v (below_top d') (ord_mem o r)
      (sharp_ambient_ordered_mem_fields (v.trans o (below_top d')) z).1
    rcases o.2.2 _ _ y d' with eq|b|b
    · subst ℓ
      have dd := inaccessible_no_last_rank l _ d'
      exact ⟨_,dd,at_top _ _,below_top it,v.mono o (below_top dd) (at_top _ _) _ z⟩
    · exact ⟨_,d',b,it,z⟩
    have dd := inaccessible_no_last_rank l _ y
    have bt := below_top b
    exact ⟨_,dd,at_top _ _,(ord_mem o dd).1 _ bt _ it,v.mono o (below_top dd) bt _ z⟩
  have ot := ordinal_succ_native o
  have dt := at_top V δ
  obtain ⟨R,Y,j,f,ty,el,ax,lk,fix,jump,_,read⟩ := ss _ lv nd _ ot dt
  have k := ot.1 _ dt _ y
  have low : V.mem x (V.app R ℓ) := by rwa [f.agree v ot (below_top dt) (below_top y)]
  have fx := rankPointFixed f ot h k el ty fix _ low
  have q := f.mono ot (at_top _ _) k _ low
  have w : V.mem (V.ordered i x) (V.app R ν) := by rwa [f.agree v ot (below_top dt) (below_top nd)]
  have law : relativeTicket V (fun _ s => ∃ z, V.mem z (s 0) ∧ V.atPair (s 1) z (s 2)) := by
    apply relativeTicket.hit
    apply relativeTicket.atPair
  have tr := f.trans ot (at_top _ _)
  have jv := (el.map_ordinal ty lk h.1.1).1 _ jump _ iv
  have z' := ((innerEmbedding.ofFull el tr ty).read law (push ℓ (push a.ρ (V.env x)))
    (by rintro (_|_|n); exact lk; exact ax; exact q)).mpr
  obtain ⟨i',ii,g'⟩ := z' ⟨i,jv,by change V.atPair (V.app j a.ρ) i (V.app j x); rw [fx]; exact (read _ w).mp t⟩
  refine ⟨_,ii,g',?_⟩
  rw [m] at hx ⊢
  exact rank_limit_closed_ordered p h.1.1 (inaccessible_no_last_rank h)
    (p.ordinals h.1.1 (at_top _ _) _ ii) hx

end IU13B2.Dyadic.InternalTree.Loom
