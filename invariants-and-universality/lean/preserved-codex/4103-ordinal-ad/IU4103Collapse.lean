import IU4103FinalBlock
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}


structure Scale (a t f : V) : Prop where
  map : graph f (el t) (el a)
  inc : ∀ i j x y, val f i x → val f j y → i ∈ j → x ∈ y

def pullCut (f s u : V) := ∀ i, i ∈ u ↔ ∃ y, val f i y ∧ y ∈ s

def pullCutF (f r u : Nat) : F :=
  (.all (iffF (.mem 0 (u+1)) (ex (both (valF (f+2) 1 0) (.mem 0 (r+2))))))

theorem pullCutS (env : Nat → V) (f r u : Nat) :
    sat (pullCutF f r u) env ↔ pullCut (env f) (env r) (env u) := by
  simp only [pullCutF,pullCut,sat,iffS,exS,andS,valS,push]


theorem scaleInflates (H : ZF V) (ot : ord t) (sc : Scale a t f)
    (ix : val f i x) : x ∉ i := by
  obtain ⟨D,h⟩ := sep H t (fun j => ∃ y, val f j y ∧ y ∈ j)
    (ex (both (valF 2 1 0) (.mem 0 1))) (fun _ => f)
    (by intro; simp only [exS,andS,valS,sat,push])
  intro xi
  obtain ⟨j,jD,p⟩ := H.2.1 D (fun e =>
    e i ((h i).mpr ⟨(typed sc.map ix).1,x,ix,xi⟩))
  obtain ⟨jt,y,jy,yj⟩ := (h j).mp jD
  have yt := ot.1 _ jt _ yj
  obtain ⟨z,yz⟩ := total sc.map yt
  exact p y yj ((h y).mpr ⟨yt,z,yz,sc.inc _ _ _ _ yz jy yj⟩)

theorem pullSub (sc : Scale a t f) (p : pullCut f s u') : sub u' t := by
  intro i hi
  obtain ⟨_,v,_⟩ := (p i).mp hi
  exact (typed sc.map v).1

theorem pullOrd (ot : ord t) (sc : Scale a t f) (os : ord s) (p : pullCut f s u') :
    ord u' := by
  refine ⟨?_,fun i h => ot.2 _ (pullSub sc p i h)⟩
  intro i hi j ji
  obtain ⟨x,ix,xs⟩ := (p i).mp hi
  obtain ⟨y,jy⟩ := total sc.map (ot.1 _ (typed sc.map ix).1 _ ji)
  exact (p j).mpr ⟨y,jy,os.1 x xs y (sc.inc _ _ _ _ jy ix ji)⟩

theorem pullBelow (H : ZF V) (oa : ord a) (ot : ord t) (sc : Scale a t f)
    (os : ord s) (p : pullCut f s u') : sub u' s := by
  intro i hi
  obtain ⟨x,ix,xs⟩ := (p i).mp hi
  have oi := ordMember ot (typed sc.map ix).1
  have ox := ordMember oa (typed sc.map ix).2
  rcases compareOrd H oi ox with (l|l)|l
  · exact os.1 x xs i l
  · exact l.symm ▸ xs
  · exact (scaleInflates H ot sc ix l).elim

theorem collapseLength (H : ZF V) (sc : Scale a t f)
    (sx : pullCut f s x) (ry : pullCut f r y)
    (xy : tail x y d) (sr : tail s r e) : le d e := by
  rcases compareOrd H xy.1 sr.1 with l|l
  · exact l
  obtain ⟨od,g,hg,_,mg⟩ := xy
  obtain ⟨_,k,hk,onto,mk⟩ := sr
  have index (i : V) (hi : i ∈ d) : ∃ z u j, val g i z ∧ val f z u ∧ val k j u := by
    obtain ⟨z,iz⟩ := total hg hi
    obtain ⟨zy,zx⟩ := (typed hg iz).2
    obtain ⟨u,zu,ur⟩ := (ry z).mp zy
    obtain ⟨j,ju⟩ := onto u ur (fun us => zx ((sx z).mpr ⟨u,zu,us⟩))
    exact ⟨z,u,j,iz,zu,ju⟩
  obtain ⟨D,p⟩ := sep H d (fun i => ∃ z u j, val g i z ∧ val f z u ∧ val k j u ∧ j ∈ i)
    (ex (ex (ex (both (valF 4 3 2) (both (valF 5 2 1) (both (valF 6 0 1) (.mem 0 3)))))))
    (push g (push f (fun _ => k))) (by intro; simp only [exS,andS,valS,sat,push])
  obtain ⟨z,u,j,ez,zu,ju⟩ := index e l
  obtain ⟨i,hi,m⟩ := H.2.1 D (fun v => v e ((p e).mpr
    ⟨l,z,u,j,ez,zu,ju,(typed hk ju).1⟩))
  obtain ⟨id',w,b,q,iw,wb,qb,qi⟩ := (p i).mp hi
  have qd := od.1 _ id' _ qi
  obtain ⟨c,h,n,qc,ch,nh⟩ := index q qd
  have hb := sc.inc c w h b ch wb ((mg _ _ _ _ qc iw).mp qi)
  exact (m q qi ((p q).mpr ⟨qd,c,h,n,qc,ch,nh,(mk _ _ _ _ nh qb).mpr hb⟩)).elim

def erasePoint (b g k z y : V) :=
  (z ∈ b ∧ y = z) ∨ ∃ i, val g i z ∧ val k i y
def erasePointF (b g k z y : Nat) : F :=
  (alt (both (.mem z b) (.eq y z)) (ex (both (valF (g+1) 0 (z+1)) (valF (k+1) 0 (y+1)))))

theorem erasePointS (env : Nat → V) (b g k z y : Nat) :
    sat (erasePointF b g k z y) env ↔ erasePoint (env b) (env g) (env k) (env z) (env y) := by
  simp only [erasePointF,erasePoint,orS,andS,sat,exS,valS,push]


theorem eraseInterval (H : ZF V) (oa : ord a) (ot : ord t) (ta : le t a)
    (bt : b ∈ t) (bm : sub b m) (l : tail b t d) (r : tail m t d) :
    ∃ f, Scale a t f ∧ (∀ z y, val f z y → y ∈ t ∧ (y ∈ m → z ∈ b)) := by
  obtain ⟨od,g,hg,onto,mg⟩ := l
  obtain ⟨_,k,hk,_,mk⟩ := r
  have kdom (z y : V) (h : erasePoint b g k z y) : y ∈ t ∧ (y ∈ m → z ∈ b) := by
    rcases h with ⟨zb,rfl⟩|⟨_,_,iy⟩
    · exact ⟨ot.1 _ bt _ zb,fun _ => zb⟩
    · exact ⟨(typed hk iy).2.1,fun ym => ((typed hk iy).2.2 ym).elim⟩
  obtain ⟨f,p,e⟩ := makeGraph (A:=el t) (B:=el a) H ⟨t,fun _ => Iff.rfl⟩
    (erasePoint b g k) (ex (both (pairF 1 2 0) (erasePointF 3 4 5 2 0)))
    (push b (push g (fun _ => k))) (by intros; simp only [exS,andS,pairS,erasePointS,push])
    (fun z y _ h => subOfLe oa ta _ (kdom z y h).1) (by
      intro z zt
      by_cases zb : z ∈ b
      · exact ⟨z,fun y => ⟨fun h => h.elim And.right
          (fun ⟨_,iz,_⟩ => ((typed hg iz).2.2 zb).elim),fun l => .inl ⟨zb,l⟩⟩⟩
      obtain ⟨i,iz⟩ := onto z zt zb
      obtain ⟨y,iy⟩ := total hk (typed hg iz).1
      refine ⟨y,fun w => ⟨?_,fun eq => .inr ⟨i,iz,eq.symm ▸ iy⟩⟩⟩
      rintro (⟨h,_⟩|⟨j,jz,jw⟩)
      · exact (zb h).elim
      rcases comparable H od (typed hg iz).1 (typed hg jz).1 with (l|l)|l
      · exact (irr H _ ((mg _ _ _ _ iz jz).mp l)).elim
      · subst j; exact unique hk jw iy
      · exact (irr H _ ((mg _ _ _ _ jz iz).mp l)).elim)
  refine ⟨f,⟨p,?_⟩,fun z y h => kdom z y ((e _ _).mp h).2⟩
  intro i j x y ix jy ij
  rcases ((e j y).mp jy).2 with ⟨jb,rfl⟩|⟨l,lj,ly⟩
  · have ib := ot.2 _ bt _ jb _ ij
    rcases ((e i x).mp ix).2 with ⟨_,rfl⟩|⟨_,zi,_⟩
    · exact ij
    · exact ((typed hg zi).2.2 ib).elim
  · rcases ((e i x).mp ix).2 with ⟨ib,rfl⟩|⟨h,hi,hx⟩
    · have yt := (typed hk ly).2.1
      exact included H (ordMember ot yt) (ordMember ot bt)
        (fun yb => (typed hk ly).2.2 (bm _ yb)) _ ib
    · exact (mk _ _ _ _ hx ly).mp ((mg _ _ _ _ hi lj).mpr ij)
end IU4103
