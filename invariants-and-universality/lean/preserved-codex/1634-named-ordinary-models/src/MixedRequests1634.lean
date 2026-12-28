import DemandWalk1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t)

def RequestKey (M p k : ZFSet.{u}) :=
  ∃ h ∈ M, ∃ l ∈ M, ∃ i ∈ M, ∃ A ∈ M, ∃ D ∈ M, p = pair h l ∧ h = pair i A ∧
    l = pair i D ∧ ∃ x ∈ M, ∃ z ∈ M, ∃ y ∈ M, ∃ w ∈ M, Img M A x z ∧ Img M D y w ∧
      x ∈ y ∧ ∃ s ∈ M, ∃ t ∈ M, s = pair x y ∧ t = pair i s ∧ k = pair t w

theorem request_key {k} (h : RequestKey M (pair p q) k) :
    ∃ i x z y w, p = pair i (imageAtom x z) ∧ q = pair i (imageAtom y w) ∧ x ∈ y ∧
      k = Need i x y w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,rfl,rfl,_,_,_,_,_,_,_,_,s,t,m,_,_,_,_,rfl,rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp a
  rw [s.eq,t.eq]
  exact ⟨_,_,_,_,_,rfl,rfl,m,rfl⟩

theorem request_unique {k k'} (h : RequestKey M (pair p q) k) (h' : RequestKey M (pair p q) k') :
    k = k' := by
  obtain ⟨i,x,z,y,w,rfl,rfl,_,rfl⟩ := request_key h
  obtain ⟨_,_,_,_,_,u,v,_,rfl⟩ := request_key h'
  obtain ⟨rfl,e⟩ := pair_inj.mp u
  obtain ⟨rfl,rfl⟩ := image_inj e
  obtain ⟨rfl,rfl⟩ := image_inj (pair_inj.mp v).2
  rfl

include B v in
theorem needs_in : Needs b c ∈ M := B.space.prod
  (B.space.prod v.third.1 (B.space.prod v.second.1 v.second.1)) v.second.1

include B v in
theorem mk_request (ic : i ∈ c) (xb : x ∈ b) (yb : y ∈ b) (zb : z ∈ b) (wb : w ∈ b)
    (h : x ∈ y) :
    RequestKey M (pair (pair i (imageAtom x z)) (pair i (imageAtom y w))) (Need i x y w) := by
  have m {q} (n : q ∈ atoms b) := B.transitive (atoms_in B.space v.second.1 (B.transitive B.nat omega_zero)) n
  have l := m (image_mem xb zb)
  have k := m (image_mem yb wb)
  have j := B.transitive v.third.1 ic
  have f := B.transitive v.second.1 xb
  have g := B.transitive v.second.1 yb
  have s := B.space.pairing f g
  exact ⟨_,B.space.pairing j l,_,B.space.pairing j k,_,j,_,l,_,k,rfl,rfl,rfl,_,f,_,
    B.transitive v.second.1 zb,_,g,_,B.transitive v.second.1 wb,is_img B v.second.1 xb zb,
    is_img B v.second.1 yb wb,h,_,s,_,B.space.pairing j s,rfl,rfl,rfl⟩

def Request (M b c A D : ZFSet.{u}) :=
  ZFSet.sep (fun k => ∃ t ∈ M, t ∈ prod A D ∧ RequestKey M t k) (Needs b c)

include B v in
theorem request_iff (s : Support M c b a A) (t : Support M c b a D) {k} :
    k ∈ Request M b c A D ↔
      ∃ i x z y w, Paint A i x z ∧ Paint D i y w ∧ x ∈ y ∧ k = Need i x y w := by
  constructor
  · intro h
    obtain ⟨_,_,_,u,f⟩ := mem_sep.mp h
    obtain ⟨p,l,q,n,rfl⟩ := mem_prod.mp u
    obtain ⟨_,_,_,_,_,rfl,rfl,m,rfl⟩ := request_key f
    exact ⟨_,_,_,_,_,l,n,m,rfl⟩
  rintro ⟨i,x,z,y,w,l,n,m,rfl⟩
  obtain ⟨ic,xb,zb⟩ := Paint.typed s l
  obtain ⟨_,yb,wb⟩ := Paint.typed t n
  have p := pair_mem_prod.mpr ⟨l,n⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr
    ⟨ic,pair_mem_prod.mpr ⟨xb,yb⟩⟩,wb⟩,_,B.transitive (B.space.prod s.1 t.1) p,p,
    mk_request B v ic xb yb zb wb m⟩


include B v in
theorem Support.count (h : Support M c b a A) : AtMost M omega A :=
  ⟨h.1,(v.steps B).1.reduce B h.1 h.2.2⟩

include B v in
theorem request_count (s : Support M c b a A) (t : Support M c b a D) :
    AtMost M omega (Request M b c A D) := by
  have p := (s.count B v).times B (t.count B v) B.omega_square
  let R := relation (prod A D) (Needs b c) (RequestKey M)
  have n := needs_in B v
  have u := B.space
  have z := B.transitive B.nat omega_zero
  have w := two z z
  have k := (w.cons n).cons p.1
  have rm : R ∈ M := by
    apply relation_mem u p.1 n w
    unfold RequestKey Img
    space_def u k
  have m : Request M b c A D ∈ M := by
    have eq : Request M b c A D = ZFSet.sep (fun k => ∃ t ∈ M, pair t k ∈ R) (Needs b c) := by
      apply ZFSet.ext
      intro x
      refine mem_sep.trans (Iff.trans (and_congr_right ?_) mem_sep.symm)
      intro y
      exact ⟨fun ⟨t,l,h,d⟩ => ⟨t,l,rel_mem.mpr ⟨h,y,d⟩⟩,
        fun ⟨t,l,h⟩ => ⟨t,l,(rel_mem.mp h).1,(rel_mem.mp h).2.2⟩⟩
    rw [eq]
    exact B.sep n (by internal_def)
  refine ⟨m,B.image_bound B.omega_square p.1 m rm p.2 ?_ ?_⟩
  · intro q i j a b
    obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (rel_mem.mp a).1
    exact request_unique (rel_mem.mp a).2.2 (rel_mem.mp b).2.2
  intro q x
  obtain ⟨y,t,_,l,f⟩ := mem_sep.mp x
  exact ⟨_,l,rel_mem.mpr ⟨l,y,f⟩⟩

end IU1634.Internal
