import B2EarlierRead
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


theorem descentBook.earlierAccept
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (oj : V.Ordinal j)
    (s : shiftReady G a₀ X τ W A f j κ N U Z)
    (y : moveTag V m κ p n v N) (a : V.atPair K (V.ordered f m) j)
    (b : shiftBank a₀ f β L P) (k : V.mem κ μ)
    (r : highRow G a₀ d X f τ W A j i L β μ Y)
    (o : V.Ordinal θ) (t : V.mem δ θ)
    (flt : earlierFilter V δ P U) (l : Inaccessible V δ)
    (no : ¬rivalOccurrence V ξ j K L f m n κ β) :
    acceptedShift a₀ Q m κ μ Y Z θ ∧ earlierSaved a₀ Q m κ μ Y Z θ := by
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
  have sm : V.sub U (V.app a₀.H δ) := fun _ h => b.1 _ ((flt _).mp h).1
  obtain ⟨F,ℓ,R,Y',j',e,w,q,w',w'',z,i,i₀,i₁⟩ := s.issue k r.large (b.1 _ old) o t
  obtain ⟨π,g,x,j₀⟩ := e.root
  have ma := ((h.upper _ _ _).mp a).2.1
  have p₀ := h.shift e.issuer z sm i₀ i₁ ma legal w q m₁
  have absent : ¬V.atPair Q m (V.ordered μ Y) := by
    intro claim
    obtain ⟨⟨_,_,_,_,b₁,b₂,b₃⟩,_⟩ := (h.rule.2 _ _ ma (b.1 _ old)).mp claim
    obtain ⟨rfl,_⟩ := ordered_inj (y.symm.trans b₁)
    obtain ⟨rfl,_⟩ := ordered_inj b₂
    exact not_self ((ord_mem l.1.1 r.large).1 _ k _ b₃)
  have ed := e.issuer.ellδ
  have lv := a₀.levelsOk
  have kd := lv.ordinals l.1.1 (below_top ed) _ e.issuer.kell
  have g₀ := e.issuer
  have y₀ : NominalIssuer V δ a₀.H Z κ ℓ θ (V.app a₀.H ℓ) R Y' j' :=
    ⟨g₀.h,g₀.v,g₀.kδ,g₀.ωκ,g₀.kell,g₀.ellδ,g₀.θo,g₀.δθ,g₀.r,g₀.ty,
      g₀.el,g₀.fixed,g₀.jump,g₀.inside,g₀.agree,column_level lv ed,_,kd⟩
  obtain ⟨b₀⟩ := choose_local_move y₀ (lv.trans l.1.1 (below_top ed))
  obtain ⟨π',u',v',c'⟩ := b₀.root
  have j₁ := (b₀.jumps kd).2.1 _ w
  exact ⟨⟨absent,F,ℓ,R,Y',j',e,w,q,w',w'',p₀,π,g,x,(j₀ a₀.emb).1⟩,
    _,ℓ,R,Y',j',b₀,⟨kd,absent,p₀,w,j₁,q,b₀,j₁,π',u',v',(c' a₀.emb).1⟩,
    fun _ l => flt.read e.issuer z b.1 i₀ i₁ w q m₁ l⟩

end IU13B2.Dyadic.InternalTree.Loom
