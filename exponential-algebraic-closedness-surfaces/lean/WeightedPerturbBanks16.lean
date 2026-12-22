module
public import WeightedPerturbUpper16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical BigOperators
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem perturb_lower {g:ℂ→ℂ}{z:ℂ}(an:AnalyticAt ℂ g z){U:Set ℂ}(nb:U∈𝓝 z):
    ∀ᶠs in 𝓝[≠] (0:ℂ),∃u:Fin (analyticOrderAt g z).toNat ↪ ℂ,∀i,u i∈U∧g (u i)=s:=by
  let n:=(analyticOrderAt g z).toNat
  by_cases np:0<n
  · have eq:analyticOrderAt g z=(n:ℕ∞):=by
      dsimp [n] at np ⊢
      generalize o:analyticOrderAt g z=k at np ⊢
      cases k using ENat.recTopCoe <;> simp_all
    filter_upwards [split_zero an np eq nb] with s ⟨u,hu⟩
    exact ⟨u,fun i=>⟨(hu i).1,(hu i).2.1⟩⟩
  have zz:(analyticOrderAt g z).toNat=0:=by change n=0;omega
  rw [zz];exact Filter.Eventually.of_forall (fun _=>⟨Function.Embedding.ofIsEmpty,fun i=>Fin.elim0 i⟩)
variable {I X:Type} [Fintype I] [DecidableEq X]
theorem pack_disjoint (n:I→ℕ)(read:∀i,Fin (n i)→X)
    (inj:∀i j k l,read i k=read j l→i=j)(loc:∀i,Injective (read i))(P:X→Prop)(all:∀i k,P (read i k)):
    ∃T:Finset X,T.card=∑i,n i ∧ ∀x∈T,P x:=by
  let f:(Σi,Fin (n i))→X:=fun s=>read s.1 s.2
  have fi:Injective f:=by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    obtain rfl:=inj i j k l e
    obtain rfl:=loc i e
    rfl
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ fi];simp [Fintype.card_sigma]
  · intro x m;obtain ⟨⟨i,k⟩,_,rfl⟩:=Finset.mem_image.mp m;exact all i k
theorem pack_upper (T:Finset X)(n:I→ℕ)(label:T→I)(z:T→ℂ)(h:I→ℂ→X)
    (read:∀t:T,h (label t) (z t)=t.val)(cap:∀i: I,∀U:Finset ℂ,(∀s∈U,∃t:T,label t=i ∧ z t=s)→U.card≤n i):
    T.card≤∑i,n i:=by
  let T'(i:I):Finset T:=Finset.univ.filter (fun t=>label t=i)
  have ci(i): (T' i).card≤n i:=by
    have inj:Set.InjOn z (T' i):=by
      intro x xm y ym e
      have ex:label x=i:=(Finset.mem_filter.mp xm).2
      have ey:label y=i:=(Finset.mem_filter.mp ym).2
      apply Subtype.ext;rw [←read x,←read y,ex,ey,e]
    rw [←Finset.card_image_of_injOn inj]
    apply cap
    intro s inS;obtain ⟨t,m,rfl⟩:=Finset.mem_image.mp inS;exact ⟨t,(Finset.mem_filter.mp m).2,rfl⟩
  calc
    T.card=∑i,(T' i).card:=by
      simp only [T',Finset.card_filter,Finset.sum_comm (s:=Finset.univ (α:=I))];simp
    _≤_:=Finset.sum_le_sum (fun i _=>ci i)
end EAC.ResultI.Weighted15.Divisor16
end
