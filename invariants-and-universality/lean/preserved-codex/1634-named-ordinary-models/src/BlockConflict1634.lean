import BlockWidths1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t V : ZFSet.{u}} {P : InternalForcing M}

include B in
theorem block_conflict (v : Levels M l a b c t) (w : Palette M a b V) (h : IsLocked M c b a P)
    (p q : P.Conditions) (apart : ∀ z : P.Conditions, P.le z p → P.le z q → False) :
    ∃ z ∈ BlockCells c V, RowTest M b p.val z ∧ BanTest M b q.val z := by
  have k := v.steps B
  have aux {K U W j : ZFSet.{u}} (hj : j ∈ digits) (hk : ∀ A ∈ M, Small M K A → Below M A a)
      (u : Row M c b K U) (w' : Row M c b K W) (ne : ¬ Matched M b U W)
      (l : ∀ D ∈ M, ∀ R, U = pair D R → ∀ i ∈ D, ActiveRow M p.val (pair j i) i R)
      (r : ∀ E ∈ M, ∀ S, W = pair E S → ∀ i ∈ E, ActiveRow M q.val (pair j i) i S) :
      ∃ z ∈ BlockCells c V, RowTest M b p.val z ∧ BanTest M b q.val z := by
    obtain ⟨D,dm,R,rm,E,em,S,sm,ex,ey,i,d,e,n⟩ := different_payload u w' ne
    obtain ⟨_,_,_,_,f,T⟩ := u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (ex.symm.trans f)
    obtain ⟨A,am,sub,small,code⟩ := T.2.2.2 i d
    have im := B.transitive dm d
    have jm := B.space.pairing (B.transitive B.bits hj) im
    exact ⟨_,pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hj,T.1 d⟩,w.contains A am sub (hk A am small)⟩,
      ⟨_,jm,A,am,rfl,i,im,R,rm,l D dm R ex i d,(fun x _ => code x)⟩,
      _,jm,A,am,rfl,i,im,S,sm,r E em S ey i e,
        fun m => n fun x u => (code x u).symm.trans (m x (B.transitive v.second.1 u) u)⟩
  obtain ⟨x,y,ex,hx,hy,_⟩ := (h.cond _).mp p.property
  obtain ⟨z,t,ey,hz,ht,_⟩ := (h.cond _).mp q.property
  have xm := row_in B.space hx
  have ym := row_in B.space hy
  have zm := row_in B.space hz
  have tm := row_in B.space ht
  by_cases u : Matched M b x z
  · have m : ¬ Matched M b y t := by
      intro r
      obtain ⟨j,g,f⟩ := block_merge B v h p q ⟨_,xm,_,ym,_,zm,_,tm,ex,ey,u,r⟩
      exact apart j g f
    exact aux one_digit (fun _ a s => B.compose a v.first.1 (k.1.reduce B a s)
      (k.2.1.base.omega_le B)) hy ht m
      (fun _ d _ e _ i => ⟨_,xm,_,ym,_,d,ex,i,.inr ⟨rfl,e⟩⟩)
      (fun _ d _ e _ i => ⟨_,zm,_,tm,_,d,ey,i,.inr ⟨rfl,e⟩⟩)
  exact aux zero_digit (fun _ a => k.2.1.reduce B a) hx hz u
    (fun _ d _ e _ i => ⟨_,xm,_,ym,_,d,ex,i,.inl ⟨rfl,e⟩⟩)
    (fun _ d _ e _ i => ⟨_,zm,_,tm,_,d,ey,i,.inl ⟨rfl,e⟩⟩)

include B in
theorem locked_chain (v : Levels M l a b c t) (h : IsLocked M c b a P) : Chain P b := by
  have k := v.steps B
  have s := k.2.2.square B
  have r := locked_size B v h
  have cr := s.rank r.1 r.2
  refine ⟨cr,?_⟩
  intro D dm d
  obtain ⟨V,w⟩ := palette_exists B k.2.1
  have xr := Ranked.mul B (Ranked.mul B (s.rank B.bits (s.digits_le B))
    (s.rank s.mem (B.idBound s.mem))) (k.2.2.base.rank w.size.1 w.size.2)
  have em := cells_in B dm xr.1 v.second.1
  have bounds := block_widths B v w dm (fun _ i => (h.cond _).mp (d.1 i))
  refine Wide.bound B k.2.1 ⟨xr,Ranked.subset B cr dm d.1,em.2,em.1,bounds.1,bounds.2,?_,?_⟩
    (v.second.2.1.2.1.1.1 _ v.second.2.1.1 _ v.first.2.1.1)
  · exact fun _ _ _ _ l n => ban_excludes (rel_mem.mp n).2.2 (rel_mem.mp l).2.2
  intro x i y j ne
  obtain ⟨z,t,f,g⟩ := block_conflict B v w h ⟨x,d.1 i⟩ ⟨y,d.1 j⟩
    (fun u l r => ne (congrArg Subtype.val (d.2 _ _ i j u l r)))
  exact ⟨z,t,rel_mem.mpr ⟨i,t,f⟩,rel_mem.mpr ⟨j,t,g⟩⟩

end IU1634.Internal
