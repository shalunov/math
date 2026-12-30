import B2ReturnTurn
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


/-- Save the prepared mark before choosing either the high child or
    the comparison rank. Its enumeration and response sections have
    different tags. -/
structure returnMark (a : actualAlphabet V δ) (Q m κ μ Y Z F : V.obj) : Prop where
  lawful : lawfulWidth V V.omega δ Z κ
  stage : ∃ D T, jointMark V δ a.H D a.ρ Z ∧ typeStage V δ a.H D a.ρ κ F T
  tag : V.mem m (V.app a.H δ)
  bank : ∃ P U i, V.sub P (V.app a.H δ) ∧ earlierFilter V δ P U ∧
    V.mem i κ ∧ (∀ x, V.atPair Z i x ↔ V.mem x U) ∧ V.atPair U μ Y ∧
    (∀ ν x, V.mem ν κ → V.atPair U ν x → V.atPair Q m (V.ordered ν x))

theorem returnMark.small (m₀ : returnMark a₀ Q m κ μ Y Z F) : V.mem F (V.app a₀.H δ) := by
  obtain ⟨_,_,_,p⟩ := m₀.stage
  exact p.small

theorem descentBook.saveMark
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (oj : V.Ordinal j)
    (s : shiftReady G a₀ X τ W A f j κ N U Z)
    (y : moveTag V m κ p n v N) (a : V.atPair K (V.ordered f m) j)
    (b : shiftBank a₀ f β L P)
    (r : highRow G a₀ d X f τ W A j i L β μ Y)
    (flt : earlierFilter V δ P U) (l : Inaccessible V δ)
    (no : ¬rivalOccurrence V ξ j K L f m n κ β) :
    ∃ F, returnMark a₀ Q m κ μ Y Z F := by
  have legal : ∀ ν x, V.mem ν κ → V.atPair U ν x → V.atPair Q m (V.ordered ν x) := by
    intro ν x v₀ w
    have t₀ := ((flt _).mp w).1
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
  have old := (b.2 _).mpr r.early
  have m₁ : V.atPair U μ Y := (flt _).mpr ⟨old,_,_,rfl,r.plainWidth l⟩
  obtain ⟨_,_,_,_,_,_,H',t,h',_,z,tw,w,law⟩ := s
  have g := h'.2.2.2.2.2.2
  obtain ⟨T,w₀,c,_⟩ := g.local_type law.1
  obtain ⟨F,st⟩ := typeStage.make l g.stages law.1 a₀.rankMap c w₀
  exact ⟨_,law,⟨H',T,z,st⟩,((h.upper _ _ _).mp a).2.1,
    P,U,t,b.1,flt,(ord_mem l.1.1 law.1).1 _ law.2.1 _ tw,w,m₁,legal⟩

end IU13B2.Dyadic.InternalTree.Loom
