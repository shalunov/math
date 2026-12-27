import IU11121RecursiveFirstPoint
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

def SeparateRows {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  (∀ x, Cut W.toSets x → ∃ X, RealRows R x X) ∧
  ∀ i b μ p d ρ a, Law W i b μ p d ρ → W.mem a d →
    ∃ Q U n A B C s E f g w,
      ProdSet V.toSets V.omega V.omega Q ∧ ProdSet V.toSets V.omega Q U ∧ V.mem n V.omega ∧
      Program W i (R.old Q) (R.old U) A B C ∧ Decodes W i A B C (R.old n) a ∧
      Supported R s Q U A B C ∧ Rows V k s E ∧ Weights W i b μ p d ρ a f g w ∧
      ∀ x X, W.mem x i → RealRows R x X → JointRead R Q U n E X i μ a A B C x g w

theorem separate_rows (all : CodeSupport R) (restr : Restrictions R)
    (refl : Reflections R) : SeparateRows R := by
  refine ⟨fun _ h => real_rows all h,?_⟩
  intro i b μ p d ρ a lawW ha
  obtain ⟨Q,U,n,A,B,C,s,sq,cu,mn,pg,dec,h,f,g,w,wt,_,applyTo⟩ := refl _ _ _ _ _ _ _ lawW ha
  obtain ⟨E,rowsE⟩ := rows R h.1 h.2.1
  refine ⟨Q,U,n,A,B,C,s,E,f,g,w,sq,cu,mn,pg,dec,h,rowsE,wt,?_⟩
  intro x X hx rowsX
  obtain ⟨l,lk,lm,un⟩ := exact_union rowsE.1 rowsX.1 rowsE.2.1 rowsX.2.1
  obtain ⟨W',S,q,sp,cs,ct⟩ := restr _ lk lm
  have ss := rowsE.into (fun _ m => (un _).mpr (.inl m)) S
  obtain ⟨I,b',μ',p',d',ρ',law'⟩ := law W'
  obtain ⟨A',B',C',a',f',g',w',eq,pg',dec',wt',mw,_,_,atX⟩ :=
    applyTo _ _ S q ss sp cs _ _ _ _ _ _ law'
  obtain ⟨x',mx⟩ := rowsX.2.2 _ _ S q Q (fun _ m => (un _).mpr (.inr m)) sp sq
  obtain ⟨hx',mg,null,test⟩ := atX x x' hx mx
  refine ⟨l,W',S,q,un,sp,cs,ct,fun α no no' m => ((un α).mp m).elim no no',
    I,b',μ',p',d',ρ',A',B',C',a',f',g',w',x',eq,pg',dec',wt',mx,hx',mw,mg,?_,test⟩
  exact (section_null wt hx).trans (null.trans (section_null wt' hx').symm)

end
end IU11121.Spectra.Recursive
