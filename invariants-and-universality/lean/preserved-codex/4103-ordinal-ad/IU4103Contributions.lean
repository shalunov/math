import IU4103Successor
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}


theorem highAt (H : ZF V) (ot : ord t) (hb : b ∈ t) (gh : vector h θ b)
    (g : ∀ n f, val W n f → vector f θ t)
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    (q : sup j T v) (bv : b ∈ v) (xv : x ∈ v) :
    ∃ n f z, val W n f ∧ sup f T z ∧ b ∈ z ∧ x ∈ z := by
  have go (r : V) (rv : r ∈ v) (br : le b r) :
      ∃ n f z, val W n f ∧ sup f T z ∧ b ∈ z ∧ r ∈ z := by
    obtain ⟨i,y,ti,iy,ry⟩ := (q r).mp rv
    rcases ((((e _ _).mp iy).2 r).mp ry).2 with ⟨z,iz,rz⟩|⟨n,f,z,nf,iz,bz,rz⟩
    · have rb := subOfLe (ordMember ot hb) (typed gh iz).2 _ rz
      exact (br.elim (asymm H rb) (fun e => irr H _ (e ▸ rb))).elim
    · obtain ⟨u,p,_⟩ := supExists H ot (g _ _ nf) T
      exact ⟨n,f,u,nf,p,boundSup p i z ti iz _ bz,boundSup p i z ti iz _ rz⟩
  have xt : x ∈ t := by
    obtain ⟨i,y,_,iy,xy⟩ := (q x).mp xv
    exact ((((e _ _).mp iy).2 x).mp xy).1
  rcases comparable H ot hb xt with l|l
  · exact go x xv l
  · obtain ⟨n,f,z,nf,p,bz,_⟩ := go b bv (.inr rfl)
    exact ⟨n,f,z,nf,p,bz,(ordSup ot (g _ _ nf) p).1 b bz x l⟩

theorem highRetained (H : ZF V) (ot : ord t) (hb : b ∈ t) (gj : vector j θ t)
    (g : ∀ n f, val W n f → vector f θ t)
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    (q : sup j S s) (nf : val W n f) (p : sup f S x) (bx : b ∈ x) : sub x s := by
  have gf := g n f nf
  have large (z : V) (zx : z ∈ x) (l : le b z) : z ∈ s := by
    obtain ⟨i,y,si,iy,zy⟩ := (p z).mp zx
    obtain ⟨u,iu⟩ := total gj (typed gf iy).1
    have yt := (typed gf iy).2
    have by' := l.elim (fun bz => transOfLe ot yt z zy b bz) (fun k => k.symm ▸ zy)
    exact (q z).mpr ⟨i,u,si,iu,(((e _ _).mp iu).2 z).mpr
      ⟨subOfLe ot yt _ zy,.inr ⟨n,f,y,nf,iy,by',zy⟩⟩⟩
  intro z zx
  rcases comparable H ot hb (subSup ot gf p _ zx) with l|l
  · exact large z zx l
  · exact (ordSup ot gj q).1 b (large b bx (.inr rfl)) _ l

theorem limitLow (ot : ord t) (hb : b ∈ t) (gh : vector h θ b)
    (gj : vector j θ t) (e : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    (jt : sup j T v) (low : b ∉ v) : sup h T v := by
  intro x
  constructor
  · intro xv
    obtain ⟨i,y,ti,iy,xy⟩ := (jt x).mp xv
    rcases ((((e _ _).mp iy).2 x).mp xy).2 with ⟨z,iz,xz⟩|⟨n,f,z,nf,iz,bz,_⟩
    · exact ⟨i,z,ti,iz,xz⟩
    · exact (low (boundSup jt i y ti iy _ ((((e _ _).mp iy).2 b).mpr
        ⟨hb,.inr ⟨n,f,z,nf,iz,bz,bz⟩⟩))).elim
  · rintro ⟨i,z,ti,iz,xz⟩
    obtain ⟨y,iy⟩ := total gj (typed gh iz).1
    exact boundSup jt i y ti iy x ((((e _ _).mp iy).2 x).mpr
      ⟨ot.1 _ hb _ (subOfLe (ordMember ot hb) (typed gh iz).2 x xz),.inl ⟨z,iz,xz⟩⟩)

/-- Closure under a single common allowed bound. A violation at the
supremum has a witnessing point in an actual contributing cut. -/
theorem closedBound (H : ZF V) (ov : ord v) (oe : ord e) (ds : tail s v d)
    (cof : ∀ z, z ∈ v → ∃ y l, ord y ∧ z ∈ y ∧ tail s y l ∧ le l e) : le d e := by
  rcases compareOrd H ds.1 oe with k|k
  · exact k
  obtain ⟨od,f,g,onto,m⟩ := ds
  obtain ⟨z,ez⟩ := total g k
  obtain ⟨zv,zs⟩ := (typed g ez).2
  obtain ⟨y,l,oy,zy,t,le'⟩ := cof z zv
  have el' := shorter H oy zy zs (restrictTail H ov od g onto m ez) t
  exact (irr H e (subOfLe oe le' _ el')).elim

theorem notSmall (H : ZF V) (oa : ord a) (ot : ord t)
    (sys : ∀ w, w ∈ J ↔ competing Q a θ R C t w)
    (n : ¬ small J t T) : canReach Q a θ R C t T := by
  apply Classical.byContradiction
  intro no
  apply n
  intro w wJ
  have g := (sys w).mp wJ
  obtain ⟨u,p,_⟩ := supExists H oa g.1.1 T
  by_cases ut : u ∈ t
  · exact ⟨u,ut,boundSup p⟩
  exact (no ⟨w,u,g.1,g.2.2,p,included H (ordSup oa g.1.1 p) ot ut⟩).elim
end IU4103
