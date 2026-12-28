import IU13BProjectionRamsey

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}


theorem full_size (u : Ultra M κ μ) (x : M.mem X μ) : ¬Small M κ X := by
  intro l
  obtain ⟨R,r⟩ := M.relate X κ (M.env κ) (fun s => s 0 = s 1) (by int16410)
  change M.Rel X κ R (fun y z => y = z) at r
  obtain ⟨Y,y,z⟩ := IU13B1.Sparse.rows u l R
  obtain ⟨B,c,q,s⟩ := u.inter _ _ x y
  obtain ⟨a,h,_⟩ := u.free _ c κ
  obtain ⟨b,j,k⟩ := u.free _ c a
  have eq := z a (q _ h) a b (s _ h) (s _ j)
  exact k (((r.2 _ _ (q _ h) (u.sets _ c _ j)).mp
    (eq.mp ((r.2 _ _ (q _ h) (u.sets _ c _ h)).mpr rfl))).symm)

open IU13B2.Dyadic

theorem long (o : M.Ordinal κ) (u : Ultra M κ μ) (x : M.mem X μ) :
    ∃ f, Rising M f κ X := by
  obtain ⟨B,t,f,g⟩ := Fragment.graph M X
  have e := g.total
  subst B
  have s := u.sets _ x
  have lt (i j) (a : M.mem i X) (b : M.mem j X) (l : M.mem i j) :
      M.mem (M.app f i) (M.app f j) := (g.image b).mpr ⟨i,a,l,rfl⟩
  have inj : M.InjOn f X := by
    intro i j a b eq
    rcases o.2.2 _ _ (s _ a) (s _ b) with r|r|r
    · exact r
    · have z := lt i j a b r
      rw [eq] at z
      exact (not_self M _ z).elim
    have z := lt j i b a r
    rw [eq] at z
    exact (not_self M _ z).elim
  have ot : M.Ordinal t := by
    constructor
    · intro y h z l
      obtain ⟨k,v,rfl⟩ := g.maps.2 _ h
      obtain ⟨_,p,_,rfl⟩ := (g.image v).mp l
      exact (g.maps.1.2 _ p).1
    constructor
    · intro y h z l w r
      obtain ⟨k,v,rfl⟩ := g.maps.2 _ h
      obtain ⟨_,p,a,rfl⟩ := (g.image v).mp l
      obtain ⟨_,q,b,rfl⟩ := (g.image p).mp r
      exact lt _ _ q v (o.2.1 _ (s _ v) _ a _ b)
    intro y z a b
    obtain ⟨i,v,rfl⟩ := g.maps.2 _ a
    obtain ⟨j,w,rfl⟩ := g.maps.2 _ b
    exact (o.2.2 _ _ (s _ v) (s _ w)).imp (congrArg (M.app f))
      (Or.imp (lt _ _ v w) (lt _ _ w v))
  have h : M.sub κ t := (ord_compare ot o).resolve_right
    (fun l => full_size u x ⟨t,l,f,g.maps.1,inj⟩)
  obtain ⟨b,v,_,_,r⟩ := inverse g.maps.1 inj g.maps.2
  obtain ⟨a,w,k⟩ := Wadge.restrict_map v h
  refine ⟨a,w,?_⟩
  intro i j p q m n l
  obtain ⟨i',hi,rfl⟩ := g.maps.2 _ (h _ (pair_domain w m).1)
  obtain ⟨j',hj,rfl⟩ := g.maps.2 _ (h _ (pair_domain w n).1)
  rw [←map_at v (k _ m),←map_at v (k _ n),r _ hi,r _ hj]
  obtain ⟨z,u,d,e⟩ := (g.image hj).mp l
  exact inj _ _ u hi e ▸ d

end IU13B1.Projection
