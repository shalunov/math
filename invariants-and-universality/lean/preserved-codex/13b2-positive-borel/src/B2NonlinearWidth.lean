import B2ShiftedWidth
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
variable {CL LL₀ π₁ QQ : a₀.ext.obj} {Z₁ Z₂ C₁ I₁ H₁ : V.obj}
variable {LL₁ : V.obj}

def responseAt (a : actualAlphabet V δ) (d : V.obj) (J C : a.ext.obj) (i μ : V.obj) :=
  a.ext.app (a.emb.j d) (a.ext.app J (a.ext.app C (a.emb.j i))) = a.emb.j μ

def offerAt (a : actualAlphabet V δ) (d : V.obj) (I C : a.ext.obj) (i κ : V.obj) :=
  a.ext.app (a.emb.j d) (a.ext.app a.F (a.ext.app I (a.ext.app C (a.emb.j i)))) = a.emb.j κ

theorem tagPolicy.nonlinear
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (t : responseLedger a₀ d Q RR PP II JJ)
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (l : Woodin V δ)
    (orig : OriginalTreeDiagram V LL₁ I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map LL₁ V.omega U)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app LL₁ i) Z)
    (sub : V.sub C₁ V.omega) (region : V.sub D C₁)
    (closed : ∀ i j, V.mem i D → V.mem j C₁ → V.atPair I i j → V.mem j D)
    (nonempty : V.mem n D)
    (pos : CopyPosition a₀.ext (a₀.emb.j LL₁) (a₀.emb.j I) (a₀.emb.j J) π₁ QQ (a₀.emb.j n) LL₀)
    (a : a₀.ext.Map CL (a₀.emb.j D) a₀.ext.omega)
    (loc : ∀ i μ, V.mem i D → responseAt a₀ d JJ CL i μ → V.mem μ (V.app LL₁ i)) :
    ∃ t c, V.mem t D ∧ CopyPosition a₀.ext (a₀.emb.j LL₁) (a₀.emb.j I) (a₀.emb.j J) π₁ QQ
      (a₀.emb.j t) c ∧ ∀ u f μ κ, V.mem u C₁ → V.atPair I t u → StageArrow V J t u f →
        NominalOldStep a₀.emb (V.app LL₁ t) (V.app LL₁ u) f QQ c →
        responseAt a₀ d JJ CL t μ → offerAt a₀ d II CL u κ → ¬ V.sub κ (V.app f μ) := by
  obtain ⟨P,m,g⟩ := z.labelGraph t h d₀ l a
  have labels : ∀ i, a₀.ext.mem i (a₀.emb.j D) →
      a₀.ext.mem (a₀.ext.app P i) (a₀.ext.app (a₀.emb.j LL₁) i) := by
    intro i w
    obtain ⟨e,v,rfl⟩ := (a₀.emb.members _ _).mp w
    obtain ⟨μ,_,_,_,p,u,_⟩ := g e v
    rw [p,lift_app a₀.emb lm (sub _ (region _ v)),a₀.emb.mem]
    exact loc _ _ v u
  obtain ⟨i,c,ib,o,b₁⟩ := nonlinearTest orig tr lm bd sub region closed nonempty pos m labels
  refine ⟨i,c,ib,o,?_⟩
  intro j f μ κ jb ij ff step e y r
  have b₂ := closed _ _ ib jb ij
  obtain ⟨μ₀,_,_,_,p,u,_⟩ := g i ib
  obtain ⟨ν,κ',_,vk,q,_,s⟩ := g j b₂
  have h₁ := a₀.emb.inj _ _ (u.symm.trans e)
  have h₂ := a₀.emb.inj _ _ (s.symm.trans y)
  subst μ₀ κ'
  have fm := (orig.admissible _ _ _ (sub _ (region _ ib)) (sub _ jb) (.inr ij) ff).1
  apply b₁ j f jb ij ff step
  rw [p,q,lift_app a₀.emb fm (loc _ _ ib e),a₀.emb.mem]
  exact r ν vk


end IU13B2.Dyadic.InternalTree.Loom
