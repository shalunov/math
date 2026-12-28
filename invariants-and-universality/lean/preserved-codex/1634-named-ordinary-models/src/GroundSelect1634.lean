import GroundIteration1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {X Y R s t : ZFSet.{u}} (B : Ground M l)

def LeastEntry (M Y R f x y : ZFSet.{u}) :=
  pair x y ∈ R ∧ ∃ i ∈ M, pair y i ∈ f ∧
    ¬ ∃ z ∈ M, ∃ j ∈ M, z ∈ Y ∧ pair x z ∈ R ∧ pair z j ∈ f ∧ j ∈ i

include B in
theorem Ground.minimize (hx : X ∈ M) (hy : Y ∈ M) (hr : R ∈ M)
    (ht : ∀ x ∈ X, ∃ y ∈ Y, pair x y ∈ R)
    (ord : OrdinalSet t) (htm : t ∈ M) (below : Below M Y t) :
    ∃ F ∈ M, IsFunc X Y F ∧ F ⊆ R := by
  obtain ⟨f,hf,k⟩ := below
  let F := relation X Y (LeastEntry M Y R f)
  have fm : F ∈ M := B.rel hx hy (by unfold LeastEntry; internal_def)
  refine ⟨F,fm,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro x u
    let d := fun i => ∃ y ∈ Y, pair x y ∈ R ∧ pair y i ∈ f
    obtain ⟨y,v,e⟩ := ht x u
    obtain ⟨i,a,_⟩ := k.1.2 _ v
    obtain ⟨j,⟨b,⟨z,c,p,q⟩,l⟩,uniq⟩ := ord.least (d := d)
      ⟨i,(pair_mem_prod.mp (k.1.1 a)).2,y,v,e,a⟩
    refine ⟨z,rel_mem.mpr ⟨u,c,p,_,B.transitive htm b,q,?_⟩,?_⟩
    · rintro ⟨w,_,i,_,r,s,v,t⟩
      exact l i t ⟨w,r,s,v⟩
    intro w hw
    obtain ⟨_,r,s,i,_,v,t⟩ := rel_mem.mp hw
    have h : i = j := uniq i ⟨(pair_mem_prod.mp (k.1.1 v)).2,⟨w,r,s,v⟩,by
      rintro a b ⟨z,y,m,n⟩
      exact t ⟨_,B.transitive hy y,_,B.transitive htm
        (pair_mem_prod.mp (k.1.1 n)).2,y,m,n,b⟩⟩
    exact k.2 _ _ _ (h ▸ v) q
  intro z hz
  obtain ⟨_,_,_,_,_,rfl,h,_⟩ := mem_sep.mp hz
  exact h

include B in
theorem Ranked.pick (k : Ranked M Y) (hx : X ∈ M) (hr : R ∈ M)
    (ht : ∀ x ∈ X, ∃ y ∈ Y, pair x y ∈ R) :
    ∃ F ∈ M, IsFunc X Y F ∧ F ⊆ R := by
  obtain ⟨hy,t,hm,v,d⟩ := k
  exact B.minimize hx hy hr ht v.1.1 hm d

include B in
theorem Ground.reverse (hx : X ∈ M) (hy : Y ∈ M) (hr : R ∈ M)
    (ht : ∀ x ∈ X, ∃ y ∈ Y, pair y x ∈ R)
    (uniq : ∀ y i j, pair y i ∈ R → pair y j ∈ R → i = j)
    (ord : OrdinalSet t) (htm : t ∈ M) (below : Below M Y t) :
    Below M X Y := by
  let D := relation X Y (fun x y => pair y x ∈ R)
  have hd : D ∈ M := B.rel hx hy (by internal_def)
  obtain ⟨F,hm,hf,h⟩ := B.minimize hx hy hd (by
    intro x u
    obtain ⟨y,z,w⟩ := ht x u
    exact ⟨y,z,rel_mem.mpr ⟨u,z,w⟩⟩) ord htm below
  exact ⟨F,hm,hf,fun _ _ _ a b => uniq _ _ _ (rel_mem.mp (h a)).2.2 (rel_mem.mp (h b)).2.2⟩

include B in
theorem Ground.short (n : Next M s t) (h : s ∈ M) (k : t ∈ M)
    {i} (hi : i ∈ t) : Below M i s := by
  have hm := B.transitive k hi
  have w := n.2.1.1
  obtain ⟨j,⟨hj,ij,least⟩,_⟩ := w.least (d := fun j => Below M i j)
    ⟨i,hi,B.below_sub hm hm (fun _ a => a)⟩
  have jm := B.transitive k hj
  have initial : MixedBV.Ground.Relative.Initial M j :=
    ⟨w.sub hj,fun z hz u => least _ hz (B.compose hm (B.transitive jm hz) ij u)⟩
  rcases w.2.2 j hj s n.1 with e|e|e
  · exact B.compose hm h ij (B.below_sub jm h (fun _ q => w.2.1 _ n.1 _ e _ q))
  · exact e ▸ ij
  exact (n.2.2 _ hj ⟨e,initial⟩).elim

end IU1634.Internal
