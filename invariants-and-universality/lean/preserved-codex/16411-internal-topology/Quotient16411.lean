import Relation16411

/-! Internal group operations on the Hausdorff quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {s u : M.obj}

theorem Scale.prod {x y a b : Pt G} (h : Scale G s u)
    (hx : Same u x a) (hy : Same u y b) : Same u (x*y) (a*b) :=
  fun _ hi => h.tri hi (h.right (nextN hi) (hx _ (nextN hi)) y) ((hy _ (nextN hi)).left a)

theorem Scale.quotient (h : Scale G s u) :
    ∃ X m e n q, M.sub X (M.power G.carrier) ∧ Raw G u X m e n q := by
  obtain ⟨X,q,hX,hq,o,k⟩ := h.classes
  obtain ⟨D,d⟩ := M.cartesian X X
  obtain ⟨r,hr⟩ := M.relate D X (push q (M.env G.mul))
    (fun s => ∃ a b x y z, s 0 = M.ordered a b ∧ M.atPair (s 2) x a ∧ M.atPair (s 2) y b ∧
      Mult M (s 3) x y z ∧ M.atPair (s 2) z (s 1)) (by unfold Mult; sets16410)
  change M.Rel D X r (fun p c => ∃ a b x y z, p = M.ordered a b ∧ M.atPair q x a ∧
    M.atPair q y b ∧ Mult M G.mul x y z ∧ M.atPair q z c) at hr
  have tot (p) (hp : M.mem p D) : ∃ c, M.mem c X ∧ ∃ a b x y z, p = M.ordered a b ∧
      M.atPair q x a ∧ M.atPair q y b ∧ Mult M G.mul x y z ∧ M.atPair q z c := by
    obtain ⟨a,b,ha,hb,rfl⟩ := (d _).mp hp
    obtain ⟨x,hx,rfl⟩ := o a ha
    obtain ⟨y,hy,rfl⟩ := o b hb
    exact ⟨_,(hq.2 _ (closed G hx hy)).1,_,_,x,y,_,rfl,(hq.2 x hx).2,(hq.2 y hy).2,
      (mult G hx hy).mpr rfl,(hq.2 _ (closed G hx hy)).2⟩
  obtain ⟨m,hm,v⟩ := ZFCModel.select hr tot
  obtain ⟨l,hl⟩ := M.relate X X (push q (M.env G.inv))
    (fun s => ∃ x y, M.atPair (s 2) x (s 0) ∧ M.atPair (s 3) x y ∧ M.atPair (s 2) y (s 1))
    (by sets16410)
  change M.Rel X X l (fun a b => ∃ x y, M.atPair q x a ∧ M.atPair G.inv x y ∧ M.atPair q y b) at hl
  have inv (a) (ha : M.mem a X) : ∃ b, M.mem b X ∧
      ∃ x y, M.atPair q x a ∧ M.atPair G.inv x y ∧ M.atPair q y b := by
    obtain ⟨x,hx,rfl⟩ := o a ha
    have i := G.unary.2 x hx
    exact ⟨_,(hq.2 _ i.1).1,x,_,(hq.2 _ hx).2,i.2,(hq.2 _ i.1).2⟩
  obtain ⟨n,hn,z⟩ := ZFCModel.select hl inv
  refine ⟨X,m,M.app q G.id,n,q,hX,⟨D,d,hm⟩,hn,hq,o,rfl,?_,?_,k⟩
  · intro x y
    obtain ⟨a,b,c,f,g,eq,p,t,w,j⟩ := v _ ((d _).mpr
      ⟨_,_,(hq.2 _ x.property).1,(hq.2 _ y.property).1,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    let l : Pt G := ⟨c,(pair_domain hq p).1⟩
    let r : Pt G := ⟨f,(pair_domain hq t).1⟩
    have a := h.prod ((k x l).mp (map_at hq p).symm) ((k y r).mp (map_at hq t).symm)
    rw [(mult G l.property r.property).mp w] at j
    exact ((k _ _).mpr a).trans (map_at hq j)
  · intro x
    obtain ⟨a,b,p,t,j⟩ := z _ (hq.2 _ x.property).1
    let y : Pt G := ⟨a,(pair_domain hq p).1⟩
    have v := (k x y).mp (map_at hq p).symm
    rw [← map_at G.unary t] at j
    exact ((k (x⁻¹) (y⁻¹)).mpr (fun i hi => h.flip hi (v i hi))).trans (map_at hq j)

def Records (M : ZFCModel.{u}) (A a b c u X m e n q : M.obj) :=
  (∃ D, M.Product X X D ∧ M.Map m D X) ∧ M.Map n X X ∧ M.Map q A X ∧
  (∀ y, M.mem y X → ∃ x, M.atPair q x y) ∧ M.atPair q b e ∧
  (∀ x y z i j l, Mult M a x y z → M.atPair q x i → M.atPair q y j →
    M.atPair q z l → Mult M m i j l) ∧
  (∀ x y i j, M.atPair c x y → M.atPair q x i → M.atPair q y j → M.atPair n i j) ∧
  (∀ x y i j, M.atPair q x i → M.atPair q y j → (i = j ↔ Kernel M a c u x y))

theorem records (h : Scale G s u) {X m e n q} :
    Records M G.carrier G.mul G.id G.inv u X m e n q ↔ Raw G u X m e n q := by
  constructor
  · rintro ⟨⟨D,d,p⟩,j,v,o,b,l,r,k⟩
    refine ⟨⟨D,d,p⟩,j,v,?_,map_at v b,?_,?_,?_⟩
    · intro y hy
      obtain ⟨x,f⟩ := o y hy
      exact ⟨x,(pair_domain v f).1,map_at v f⟩
    · intro x y
      obtain ⟨t,et,f⟩ := l _ _ _ _ _ _ ((mult G x.property y.property).mpr rfl)
        (v.2 _ x.property).2 (v.2 _ y.property).2 (v.2 _ (x*y).property).2
      subst t
      exact (map_at p f).symm
    · intro x
      exact (map_at j (r _ _ _ _ (G.unary.2 _ x.property).2 (v.2 _ x.property).2
        (v.2 _ (x⁻¹).property).2)).symm
    · intro x y
      exact (k _ _ _ _ (v.2 _ x.property).2 (v.2 _ y.property).2).trans (h.kernel x y)
  · intro r
    have v := r.graph
    refine ⟨r.binary,r.unary,v,?_,?_,?_,?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := r.onto y hy
      exact ⟨x,(v.2 x hx).2⟩
    · rw [← r.unit]
      exact (v.2 _ G.unit_mem).2
    · intro x y z i j l f p t b
      let X' : Pt G := ⟨x,(pair_domain v p).1⟩
      let Y' : Pt G := ⟨y,(pair_domain v t).1⟩
      apply (mult r.group (pair_domain v p).2 (pair_domain v t).2).mpr
      rw [← map_at v p,← map_at v t,← map_at v b,(mult G X'.property Y'.property).mp f]
      exact r.mul X' Y'
    · intro x y i j f p t
      let a : Pt G := ⟨x,(pair_domain v p).1⟩
      have e : j = M.app n i := by
        rw [← map_at v p,← map_at v t,← map_at G.unary f]
        exact r.inv a
      rw [e]
      exact (r.unary.2 _ (pair_domain v p).2).2
    · intro x y i j p t
      let a : Pt G := ⟨x,(pair_domain v p).1⟩
      let b : Pt G := ⟨y,(pair_domain v t).1⟩
      rw [← map_at v p,← map_at v t]
      exact (r.ker a b).trans (h.kernel a b).symm

end IU16411.Top
