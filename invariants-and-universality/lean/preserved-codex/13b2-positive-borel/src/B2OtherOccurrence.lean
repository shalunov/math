import B2HighReturn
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

/-- A failed shifted inclusion leaves an actual old competing
    occurrence. It is either on another word of the same length,
    or it is too early on the selected word. -/
def rivalOccurrence (V : ZFCModel.{0}) (ξ j K L f m n κ β : V.obj) :=
  ∃ ν r w α, V.mem ν κ ∧ V.Map w n ξ ∧
    V.atPair L (V.ordered f (V.ordered ν r)) β ∧
    V.mem α (V.succ j) ∧ V.atPair K (V.ordered w m) α ∧
    (∀ i, V.mem i α → ¬V.atPair K (V.ordered w m) i) ∧
    (∀ y, V.atPair L (V.ordered w (V.ordered ν r)) y → ¬V.mem (V.succ (V.succ y)) α) ∧
    (w ≠ f ∨ V.sub α (V.succ (V.succ β)))

theorem descentBook.shiftOrRival
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (oj : V.Ordinal j)
    (s : shiftReady G a₀ X τ W A f j κ N P Z)
    (y : moveTag V m κ p n v N) (a : V.atPair K (V.ordered f m) j)
    (b : shiftBank a₀ f β L P) (k : V.mem κ μ)
    (r : highRow G a₀ d X f τ W A j i L β μ Y)
    (o : V.Ordinal θ) (t : V.mem δ θ) :
    acceptedShift a₀ Q m κ μ Y Z θ ∨ rivalOccurrence V ξ j K L f m n κ β := by
  by_cases z : ∀ ν x, V.mem ν κ → V.atPair P ν x → V.atPair Q m (V.ordered ν x)
  · exact .inl (h.accept s k r.large y a b r.early o t z)
  right
  by_contra no
  apply z
  intro ν x v₀ t₀
  apply (h.rule.2 _ _ ((h.upper _ _ _).mp a).2.1 (b.1 _ t₀)).mpr
  by_contra fail
  rcases badReply.exact.mpr fail with u|⟨w,α,_,az,kw,first₀,bad⟩
  · exact u ⟨_,_,_,_,y,rfl,v₀⟩
  obtain ⟨_,_,_,_,κ',p',n',v',N',tag,_,mw,_⟩ := (h.upper _ _ _).mp kw
  have e := (y.inj (κ := κ) (μ := κ') (q := p') (i := n') (u := v') (T := N') tag).2.2.1
  subst n'
  have good := (b.2 _).mp t₀
  refine no ⟨ν,x,w,α,v₀,mw,good,az,kw,first₀,bad,?_⟩
  by_cases df : w = f
  · subst w
    exact .inr ((ord_compare (ord_mem oj (oj.1 _ r.tall _ (at_top _ _)))
      (ord_mem (ordinal_succ_native oj) az)).resolve_right (bad _ good))
  exact .inl df

end IU13B2.Dyadic.InternalTree.Loom
