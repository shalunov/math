module
public import WeightedPhysicalInitial15
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {K:Type} [Field K]

def planePowers (a b:ℕ) : Fin 2→₀ℕ := Finsupp.single 0 a+Finsupp.single 1 b
def poleFraction (u:MvPowerSeries (Fin 2) K) (a b:ℤ) : CompletedFrac K 2 :=
  signedFraction u (planePowers (-a).toNat (-b).toNat) (planePowers a.toNat b.toNat)

theorem pole_initial (w:Fin 2→ℕ) (pos:∀i,w i≠0) (u:MvPowerSeries (Fin 2) K)
    (hu:MvPowerSeries.coeff 0 u≠0) (a b:ℤ) :
    let x:=physicalEmbedding w pos (poleFraction u a b)
    x.orderTop=((-((w 0:ℤ)*a+(w 1:ℤ)*b)):ℤ) ∧
    x.leadingCoeff=residueMonomial (![-a,-b]:Row 2) (MvPowerSeries.coeff 0 u) := by
  have v:=physical_initial w pos u hu (planePowers (-a).toNat (-b).toNat) (planePowers a.toNat b.toNat)
  have e : ∀j:ℤ, (((-j).toNat:ℤ)-(j.toNat:ℤ))= -j := by intro j; omega
  have weight : ∀ x y:ℕ, ((Finsupp.weight w (planePowers x y):ℕ):ℤ)=(x:ℤ)*(w 0)+(y:ℤ)*(w 1) := by
    intro x y; simp [planePowers,Finsupp.weight_single,nsmul_eq_mul]
  refine ⟨v.1.trans (congrArg (WithTop.some : ℤ→WithTop ℤ) ?_),?_⟩
  · rw [weight,weight]
    linear_combination (w 0:ℤ)*e a + (w 1:ℤ)*e b
  · rw [poleFraction,v.2]
    congr 1
    ext i; fin_cases i <;> simp [planePowers,exps,Finsupp.single_apply] <;> omega

theorem actual_scaled_crossing {ι:Type} [Fintype ι]
    (l₀ l₁:ℤ) (l0:0<l₀) (l1:0<l₁) (a b:ι→ℤ)
    (nonpos:∀i,a i≤0) (somePos:∃i,0<b i)
    (v:MvPowerSeries (Fin 2) K) (hv:MvPowerSeries.coeff 0 v≠0)
    (u:ι→MvPowerSeries (Fin 2) K) (hu:∀i,MvPowerSeries.coeff 0 (u i)≠0) :
    ∃ (p q k l:ℕ) (i:ι) (pos:∀j:Fin 2,(![p,q]:Fin 2→ℕ) j≠0),
      0<k ∧ 2*k<l ∧
      let Φ:=physicalEmbedding (K:=K) ![p,q] pos
      let τ:Branch K 2:=HahnSeries.single 1 1
      let fast:=τ^l * Φ (poleFraction v l₀ l₁)
      let slow (j:ι):=τ^k * Φ (poleFraction (u j) (a j) (b j))
      fast.orderTop=0 ∧ (slow i).orderTop=0 ∧ (∀j,0≤(slow j).orderTop) ∧
      AlgebraicIndependent K (![fast.coeff 0,(slow i).coeff 0]:Fin 2→ResidueField K 2) := by
  obtain ⟨p,q,i,pp,qp,ki,kl,cap,bi,det⟩:=crossing_weights l₀ l₁ l0 l1 a b nonpos somePos
  let w:Fin 2→ℕ:=![p,q]
  have pos(j:Fin 2):w j≠0 := by fin_cases j; exact pp.ne'; exact qp.ne'
  let L:ℤ:=(p:ℤ)*l₀+(q:ℤ)*l₁
  let M:ℤ:=(p:ℤ)*a i+(q:ℤ)*b i
  have EL : (L.toNat:ℤ)=L:=Int.toNat_of_nonneg (by dsimp [L];positivity)
  have EM : (M.toNat:ℤ)=M:=Int.toNat_of_nonneg ki.le
  let Φ:=physicalEmbedding (K:=K) w pos
  have fast:=pole_initial w pos v hv l₀ l₁
  have slow (j:ι):=pole_initial w pos (u j) (hu j) (a j) (b j)
  have hf:=rescale_initial (Φ (poleFraction v l₀ l₁)) (k:=L.toNat) (EL.symm ▸ fast.1)
  have hs:=rescale_initial (Φ (poleFraction (u i) (a i) (b i))) (k:=M.toNat) (EM.symm ▸ (slow i).1)
  refine ⟨p,q,M.toNat,L.toNat,i,pos,by omega,by omega,hf.1,hs.1,?_,?_⟩
  · intro j
    apply regular_rescale_of_cap
    rw [(slow j).1,WithTop.coe_le_coe,EM]
    exact neg_le_neg (cap j)
  · let c:Fin 2→Kˣ:=![Units.mk0 _ hv,Units.mk0 _ (hu i)]
    have ind:=crossing_residue_independent (-l₀) (-l₁) (-(a i)) (-(b i)) (by simpa using det.ne') c
    rw [hf.2,hs.2,fast.2,(slow i).2]
    convert ind using 1
    funext j; fin_cases j <;> rfl

end EAC.ResultI.Weighted15
end
