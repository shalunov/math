import B2NonlinearWidth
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

/-- At some retained position, no short issuer of length at least
    the *unshifted* offered width can implement the next square at the
    parent reply critical point. This test does not require a fixed
    predecessor function, consecutive stages, or a preselected branch. -/
theorem tagPolicy.nominalWidthGate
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
    (loc : ∀ i μ, V.mem i D → responseAt a₀ d JJ CL i μ → V.mem μ (V.app LL₁ i))
    (play : NominalOldPlay a₀.emb LL₁ I J C₁ π₁ QQ) :
    ∃ t u f μ κ, V.mem t D ∧ V.mem u D ∧ V.atPair I t u ∧ StageArrow V J t u f ∧
      responseAt a₀ d JJ CL t μ ∧ offerAt a₀ d II CL u κ ∧
      V.mem (V.app f μ) κ ∧
      ∀ W' H' ℓ θ R Y j' (m : localMove V δ W' H' μ ℓ θ R Y j' (V.app LL₁ t)),
        m.f = f → V.mem ℓ κ := by
  obtain ⟨t₀,c₀,v,p₀,q⟩ := z.nonlinear t h d₀ l orig tr lm bd sub region closed nonempty pos a loc
  obtain ⟨u,f,r,w,g,s⟩ := play _ (region _ v) _ p₀
  have i₁ := closed _ _ v r w
  obtain ⟨μ,_,ma,mb,k,_⟩ := z.widths t h d₀ l (a.2 _ ((a₀.emb.mem _ _).mpr v)).1
  obtain ⟨_,κ,o,_,_,d₁⟩ := z.widths t h d₀ l (a.2 _ ((a₀.emb.mem _ _).mpr i₁)).1
  have e := q _ _ _ _ r w g s k d₁
  have mo := ord_mem (ord_mem l.1.1.1 ma) mb
  have fm := orig.admissible _ _ _ (sub _ (region _ v)) (sub _ r) (.inr w) g
  have mi := loc _ _ v k
  have fo := fm.map_ordinal (orig.ranks _ (sub _ r)) mi mo
  have ko := ord_mem l.1.1.1 o
  refine ⟨t₀,u,f,μ,κ,v,i₁,w,g,k,d₁,(ord_compare fo ko).resolve_left e,?_⟩
  intro W' H' ℓ θ R Y j' m' eq
  apply (ord_compare (ord_mem l.1.1.1 m'.issuer.ellδ) ko).resolve_left
  intro sub'
  apply e
  rw [← eq]
  exact fun _ y => (m'.jumps mi).2.1 _ (sub' _ y)


end IU13B2.Dyadic.InternalTree.Loom
