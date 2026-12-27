import IU11121RecursiveColor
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

def Outside {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (i μ d α s : W.obj) :=
  ∀ a, W.mem a d →
    ∃ h, W.sub h i ∧ W.AtMost h W.omega ∧ ∀ x, W.mem x i → ¬ W.mem x h →
      OmittedAt R i μ a x (W.app s x) (W.app α x)

theorem outside {F' Y' D' c' α : W.obj} (ex : Exceptional R i₁ b₁ μ₁ p₁ d₁ ρ₁ F')
    (sel : Selected W i₁ (R.old k) F' Y' D' α c' s₁) : Outside R i₁ μ₁ d₁ α s₁ := by
  intro a ha
  obtain ⟨Q,U,n,A,B,C,_,E,_,_,_,sq,cube,hn,pg,dec,_,_,_,apart⟩ := ex _ ha
  obtain ⟨h,hi,hm,_,read⟩ := apart _ sel.1 sel.2.1
  refine ⟨h,hi,hm,?_⟩
  intro x hx miss
  obtain ⟨j,X,jk,ej,_,je,jx,join⟩ := read x hx miss (sel.2.2.2.2.1 _ hx).1
  obtain ⟨l,W',S,p,_,sp,cs,_,excluded,I,b',μ',p',d',ρ',A',B',C',a',f',g',w',x',
    eq,pg',dec',wt',mx,hx',_,_,null,test⟩ := join
  exact ⟨l,W',S,p,j,Q,U,n,sp,cs,jk,excluded _ je jx,ej,sq,cube,hn,A,B,C,pg,dec,
    I,b',μ',p',d',ρ',A',B',C',a',f',g',w',x',eq,pg',dec',wt',mx,hx',null,
    dec _ _ hx (sel.2.2.2.1.2 _ hx).1,fun _ _ hz mz => (test _ _ hz mz).2⟩

/-- The index set is the actual old set of rows. The two size tests
are in the extension, so no cardinal preservation is implicit. -/
def Coordinated {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∀ i b μ p d ρ, Law W i b μ p d ρ →
    ∃ F Y, Assigned R i F ∧ Exceptional R i b μ p d ρ F ∧
      (∃ array l b' ν X, ArrayBit R array ∧ RealPair R array l i b' ν X Y) ∧
      W.Map Y (R.old k) i ∧ W.InjOn Y (R.old k) ∧ W.AtMost (R.old k) (W.power W.omega) ∧
      ∀ w, W.InfiniteCard w → W.Next w (R.old k) → W.AtMost (W.power W.omega) (R.old k) →
      ∃ D α c s, (∀ a, W.mem a D ↔ W.mem a d ∧ Ample W w (R.old k) i Y a) ∧
        Selected W i (R.old k) F Y D α c s ∧ W.InjOn s i ∧ Outside R i μ d α s

theorem coordinate (prep : Prepared R) : Coordinated R := by
  intro i b μ p d ρ lawW
  obtain ⟨F,assigned,ex⟩ := prep.2.2.2.2.2 _ lawW.1.1.1
  obtain ⟨_,_,_,_,arr,_,_,_,_,l,_,_,_,_,_,_,_,_,I,B,ν,X,Y,_,_,array,_,_,_,pair,graph,_⟩ := prep.1
  obtain rfl := same_interval lawW.1.1.1 pair.1.1.1
  have my := graph.2.2.1
  have iy := graph.2.2.2.1
  have exc := ex _ _ _ _ _ lawW
  refine ⟨F,Y,assigned,exc,⟨arr,l,B,ν,X,array,pair⟩,my,iy,
    ZFCModel.trans ⟨Y,my,iy⟩ (interval_size lawW.1.1.1 (W.refl_bound _)),?_⟩
  intro w inf nw bound
  obtain ⟨D,α,c,s,hd,sel,inj⟩ := color lawW inf nw bound assigned.1
    (fun x hx => ⟨(assigned.2 _ hx).1,(assigned.2 _ hx).2.1⟩) my iy
  exact ⟨D,α,c,s,hd,sel,inj,outside exc sel⟩

end
end IU11121.Spectra.Recursive
