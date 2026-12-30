import B2OwnTruthMeet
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


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


def alteredRequest (V : ZFCModel.{0}) : rowRequest V := fun X l k f g x y =>
  ∃ r s, l = V.ordered r s ∧ ∃ n i, k = V.ordered n i ∧
  ∃ b, V.atPair r x b ∧ ∃ c, V.atPair s x c ∧ ∃ d, V.atPair f b d ∧
  ∃ z, V.atPair g c z ∧ nativeAlter V X n d y i ∧ V.atPair y i z

theorem alteredRequest.formula (V : ZFCModel.{0}) : requestFormula V (alteredRequest V) := by
  unfold requestFormula alteredRequest
  refine ⟨by unfold nativeAlter nativeMap; sets16410,?_⟩
  intro a b c d x y
  repeat' first | apply nativeAlter.ticket | apply relativeTicket.unpair |
    apply relativeTicket.output | apply relativeTicket.atPair | apply relativeTicket.both

include q₀ in
theorem ownedQuotient.update (nw : V.mem n V.omega) (u : codes V n X U)
    (iw : V.mem i n) (m : V.Map g₀ D U) (x₀ : V.mem g₀ X)
    (r₀ : V.Map r C D) (s' : V.Map u₀ C D') (m' : V.Map g₁ D' X)
    (rx : V.mem r A) (sx : V.mem u₀ A) (cx : V.mem C A) (x₁ : V.mem g₁ X) :
    ∃ g, V.mem g X ∧ V.Map g C U ∧ ∀ x, V.mem x C →
      IU13B1.Large.column V n X (V.app g₀ (V.app r x)) (V.app g x) i ∧
      V.app (V.app g x) i = V.app g₁ (V.app u₀ x) := by
  have t := q₀.chart
  have a := t.insert.pairs t.trans t.omega
  have l := a _ _ (q₀.sub _ rx) (q₀.sub _ sx)
  have b := t.trans _ t.omega _ nw
  have k' := a _ _ b (t.trans _ b _ iw)
  obtain ⟨g,w,d⟩ := fiberAlter.update u iw m r₀ s' m'
  have s : V.sub U X := fun _ y => t.tuple nw ((u _).mp y)
  refine ⟨_,q₀.path.ownsRow q₀.lists q₀.low q₀.domain q₀.level cx
    (alteredRequest.formula V) l k' x₀ x₁ (fixedMapUp s w) ?_,w,d⟩
  intro x e y yx
  have z := d _ e
  have f := (m.2 _ (r₀.2 _ e).1).2
  have fx := s _ (m.2 _ (r₀.2 _ e).1).1
  have h := (m'.2 _ (s'.2 _ e).1).2
  constructor
  · rintro ⟨_,_,e₁,_,_,e₂,_,q,_,p,_,u',_,w',v,r'⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e₁
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e₂
    rw [← map_at r₀ q] at u'
    rw [← map_at s' p] at w'
    rw [← map_at m u'] at v
    have y' := (nativeAlter.iff t fx yx).mp v
    apply V.map_ext y'.2.1 z.1.2.1
    intro j a'
    by_cases eq : j = i
    · subst j
      rw [map_at y'.2.1 r',z.2,map_at m' w']
    exact (y'.2.2 _ a' eq).symm.trans (z.1.2.2 _ a' eq)
  rintro rfl
  exact ⟨_,_,rfl,_,_,rfl,_,(r₀.2 _ e).2,_,(s'.2 _ e).2,_,f,_,h,
    (nativeAlter.iff t fx yx).mpr z.1,by rw [← z.2]; exact (z.1.2.1.2 _ iw).2⟩

end IU13B2.Dyadic.InternalTree.Loom
