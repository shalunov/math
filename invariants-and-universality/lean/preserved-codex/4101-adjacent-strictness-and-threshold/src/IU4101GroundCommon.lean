import IU4101GroundSound
import IU4101InternalGroundHierarchy
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]

structure Tree (w a L K A B : V) : Prop where
  height : ord a
  ladder : IU4102.ladder w a L
  slots : ∀ i, i ∈ a → lim i → LadderDomainSet L i w
  branch : Branches w A K
  carriers : fam B (el a)
  steps : ∀ i C : V, val B i C → ∃ R, past B i R ∧ GroundHierarchyStep w L i R C

structure Side (w a L K A B P G T X : V) : Prop where
  frame : Frame P G
  hits : PositiveDown P G T
  names : Names w a L P G T K A B X
  sound : ∀ i Z, val X i Z → Coherent P G Z ∧ PositiveDown P G Z

variable {w a L K A B i P G T X Q J U Y p q x y : V}

theorem tree_exists (H : ZF V) (oa : ord a) (lad : ladder w a L)
    (slots : ∀ i, i ∈ a → lim i → LadderDomainSet L i w) (bk : Branches w A K) :
    ∃ B, Tree w a L K A B := by
  obtain ⟨B,f,s⟩ := ground_hierarchy H oa lad
  exact ⟨B,oa,lad,slots,bk,f,s⟩

theorem side_exists (H : ZF V) (tr : Tree w a L K A B)
    (fp : Frame P G) (dt : PositiveDown P G T) :
    ∃ X, Side w a L K A B P G T X := by
  obtain ⟨X,n⟩ := names_exist H tr.height tr.ladder P G T K A B
  exact ⟨X,fp,dt,n,names_sound H tr.height tr.ladder tr.slots fp tr.branch n⟩

def Common (X Y i x y p q : V) : Prop :=
  ∃ Z W d : V, val X i Z ∧ val Y i W ∧ rel Z x d p ∧ rel W y d q

def commonF (X Y i x y p q : Nat) : IU4102.F :=
  ex (ex (ex (both (valF (X+3) (i+3) 2) (both (valF (Y+3) (i+3) 1)
    (both (relF 2 (x+3) 0 (p+3)) (relF 1 (y+3) 0 (q+3)))))))

theorem commonS (s : Nat → V) (X Y i x y p q : Nat) :
    sat (commonF X Y i x y p q) s ↔
      Common (s X) (s Y) (s i) (s x) (s y) (s p) (s q) := by
  simp only [commonF,Common,exS,andS,valS,relS,push]

theorem Common.symm (h : Common X Y i x y p q) : Common Y X i y x q p := by
  obtain ⟨Z,W,d,iz,iw,v,u⟩ := h
  exact ⟨W,Z,d,iw,iz,u,v⟩

theorem Common.down (h : Common X Y i x y p q) {r s : V}
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y)
    (pr : Cone P G p r) (qs : Cone Q J q s) : Common X Y i x y r s := by
  obtain ⟨Z,W,d,iz,iw,v,u⟩ := h
  have hp := ((l.names.2 i Z iz x d p).mp v).2.2.1
  have hq := ((m.names.2 i W iw y d q).mp u).2.2.1
  exact ⟨Z,W,d,iz,iw,(l.sound i Z iz).2 x d p r hp pr v,(m.sound i W iw).2 y d q s hq qs u⟩

theorem Common.read (h : Common X Y i x y p q) {Z W C : V}
    (tr : Tree w a L K A B)
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y)
    (iz : val X i Z) (iw : val Y i W) (ic : val B i C) :
    ∃ d, d ∈ C ∧ rel Z x d p ∧ rel W y d q := by
  obtain ⟨Z',W',d,iz',iw',v,u⟩ := h
  have ez := unique l.names.1 iz' iz
  have ew := unique m.names.1 iw' iw
  subst Z' W'
  obtain ⟨C',ic',dc'⟩ := ((l.names.2 i Z iz x d p).mp v).2.1
  exact ⟨d,unique tr.carriers ic' ic ▸ dc',v,u⟩

theorem Common.make (ia : i ∈ a) (xa : x ∈ A) (ya : y ∈ A)
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y)
    (hp : p ∈ P) (hq : q ∈ Q) {d : V} (bd : row B i d)
    (v : Rule w L P G T K i X x p d) (u : Rule w L Q J U K i Y y q d) :
    Common X Y i x y p q := by
  obtain ⟨Z,iz⟩ := total l.names.1 ia
  obtain ⟨W,iw⟩ := total m.names.1 ia
  exact ⟨Z,W,d,iz,iw,(l.names.2 i Z iz x d p).mpr ⟨xa,bd,hp,v⟩,
    (m.names.2 i W iw y d q).mpr ⟨ya,bd,hq,u⟩⟩

theorem Common.rules (h : Common X Y i x y p q)
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y) :
    ∃ d : V, Rule w L P G T K i X x p d ∧ Rule w L Q J U K i Y y q d := by
  obtain ⟨Z,W,d,iz,iw,v,u⟩ := h
  exact ⟨d,((l.names.2 i Z iz x d p).mp v).2.2.2,((m.names.2 i W iw y d q).mp u).2.2.2⟩

theorem common_zero (H : ZF V) (tr : Tree w a L K A B) (ia : i ∈ a)
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y)
    (xa : x ∈ A) (ya : y ∈ A) (hp : p ∈ P) (hq : q ∈ Q) (z : void i) :
    Common X Y i x y p q ↔ EqualBits P G Q J w T U x y p q := by
  rw [paired_bits H l.frame m.frame l.hits m.hits hp hq]
  constructor
  · intro h
    obtain ⟨d,f,g⟩ := h.rules l m
    have base {P G T X x p : V} (v : Rule w L P G T K i X x p d) : Leaf P G w T x p d := by
      rcases v with ⟨_,v⟩|⟨j,_,_,_,s,_⟩|⟨il,_⟩
      · exact v
      · exact (z j (succMem s)).elim
      · exact (il.1 z).elim
    exact ⟨d,base f,base g⟩
  · rintro ⟨d,f,g⟩
    obtain ⟨C,ic⟩ := total tr.carriers ia
    obtain ⟨_,_,s⟩ := tr.steps i C ic
    rcases s with ⟨_,pow⟩|⟨j,_,s,_⟩|⟨il,_⟩
    · exact Common.make ia xa ya l m hp hq ⟨C,ic,(pow d).mpr f.2.1⟩
        (Or.inl ⟨z,f⟩) (Or.inl ⟨z,g⟩)
    · exact (z j (succMem s)).elim
    · exact (il.1 z).elim


def Reach (P G Q J K X Y j x y p q : V) : Prop :=
  ∀ n u r s : V, rel K x n u → Cone P G p r → Cone Q J q s →
    ∃ m v t z : V, rel K y m v ∧ Cone P G r t ∧ Cone Q J s z ∧ Common X Y j u v t z

theorem reach_faces (bk : Branches w A K) {k h S N j : V}
    (xk : val K x k) (yh : val K y h) (sk : RangeSet k S) (nh : RangeSet h N) :
    Reach P G Q J K X Y j x y p q ↔ Faces P G Q J S N p q (Common X Y j) := by
  constructor
  · intro f u r s us pr qs
    obtain ⟨n,nu⟩ := (sk u).mp us
    obtain ⟨m,v,t,z,⟨h',yh',mv⟩,rt,sz,c⟩ := f n u r s ⟨k,xk,nu⟩ pr qs
    exact ⟨v,t,z,(nh v).mpr ⟨m,unique bk.1 yh' yh ▸ mv⟩,rt,sz,c⟩
  · rintro f n u r s ⟨k',xk',nu⟩ pr qs
    obtain ⟨v,t,z,vn,rt,sz,c⟩ := f u r s ((sk u).mpr ⟨n,unique bk.1 xk' xk ▸ nu⟩) pr qs
    obtain ⟨m,mv⟩ := (nh v).mp vn
    exact ⟨m,v,t,z,⟨h,yh,mv⟩,rt,sz,c⟩

theorem Rule.at_succ (H : ZF V) {j d k S Z : V} (bk : Branches w A K)
    (gx : fam X (el a)) (ji : succ j i) (xk : val K x k) (sk : RangeSet k S)
    (jz : val X j Z) (h : Rule w L P G T K i X x p d) : Roster P G S Z p d := by
  rcases h with ⟨z,_⟩|⟨j',Z',k',S',s,jz',xk',sk',h⟩|⟨il,_⟩
  · exact (z j (succMem ji)).elim
  · have ej := predEq H s ji
    subst j'
    have ez := unique gx jz' jz
    have ek := unique bk.1 xk' xk
    subst Z' k'
    have es := ext H fun b => (sk' b).trans (sk b).symm
    exact es ▸ h
  · exact (il.2 ⟨j,ji⟩).elim

theorem common_succ (H : ZF V) (tr : Tree w a L K A B) (ia : i ∈ a)
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y)
    (xa : x ∈ A) (ya : y ∈ A) (hp : p ∈ P) (hq : q ∈ Q) {j : V} (ji : succ j i) :
    Common X Y i x y p q ↔ Reach P G Q J K X Y j x y p q ∧ Reach Q J P G K Y X j y x q p := by
  have ja := tr.height.1 i ia j (succMem ji)
  obtain ⟨Z,jz⟩ := total l.names.1 ja
  obtain ⟨W,jw⟩ := total m.names.1 ja
  obtain ⟨k,xk⟩ := total tr.branch.1 xa
  obtain ⟨h,yh⟩ := total tr.branch.1 ya
  obtain ⟨S,s⟩ := rangeSetExists H k
  obtain ⟨N,n⟩ := rangeSetExists H h
  have sk := (s S).mpr rfl
  have nh := (n N).mpr rfl
  rw [reach_faces tr.branch xk yh sk nh,reach_faces tr.branch yh xk nh sk]
  constructor
  · intro c
    obtain ⟨d,v,u⟩ := c.rules l m
    have f := Rule.at_succ H tr.branch l.names.1 ji xk sk jz v
    have g := Rule.at_succ H tr.branch m.names.1 ji yh nh jw u
    exact ⟨roster_faces f g (fun _ _ _ _ b _ _ _ i' j' => ⟨Z,W,b,jz,jw,i',j'⟩),
      roster_faces g f (fun _ _ _ _ b _ _ _ i' j' => ⟨W,Z,b,jw,jz,i',j'⟩)⟩
  · rintro ⟨f,g⟩
    have g' : Faces Q J P G N S q p (swap (Common X Y j)) := by
      intro v r t vn qr pt
      obtain ⟨u,z,b,us,rz,tb,h'⟩ := g v r t vn qr pt
      exact ⟨u,z,b,us,rz,tb,h'.symm⟩
    obtain ⟨D,jd⟩ := total tr.carriers ja
    obtain ⟨d,sub',left,right⟩ := paired_roster H l.frame m.frame hp hq (l.sound j Z jz).1
      (m.sound j W jw).1 f g' (fun _ _ _ _ _ _ _ _ c => c.read tr l m jz jw jd)
    obtain ⟨C,ic⟩ := total tr.carriers ia
    obtain ⟨R,pr,r⟩ := tr.steps i C ic
    rcases r with ⟨z,_⟩|⟨j',D',sj,jd',pow⟩|⟨il,_⟩
    · exact (z j (succMem ji)).elim
    · have ej := predEq H sj ji
      subst j'
      have ed := unique tr.carriers ((valPast pr).mp jd').2 jd
      subst D'
      exact Common.make ia xa ya l m hp hq ⟨C,ic,(pow d).mpr sub'⟩
        (Or.inr (Or.inl ⟨j,Z,k,S,ji,jz,xk,sk,left⟩))
        (Or.inr (Or.inl ⟨j,W,h,N,ji,jw,yh,nh,right⟩))
    · exact (il.2 ⟨j,ji⟩).elim


theorem Rule.at_limit {d k : V} (bk : Branches w A K)
    (il : lim i) (xk : val K x k) (h : Rule w L P G T K i X x p d) :
    Track L i w k X p d := by
  rcases h with ⟨z,_⟩|⟨j,_,_,_,s,_⟩|⟨_,k',xk',h⟩
  · exact (il.1 z).elim
  · exact (il.2 ⟨j,s⟩).elim
  · exact unique bk.1 xk' xk ▸ h

theorem common_limit (H : ZF V) (tr : Tree w a L K A B) (ia : i ∈ a)
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y)
    (xa : x ∈ A) (ya : y ∈ A) (hp : p ∈ P) (hq : q ∈ Q) (il : lim i) :
    Common X Y i x y p q ↔
      ∀ n j u v : V, rel L i n j → rel K x n u → rel K y n v → Common X Y j u v p q := by
  have ld := tr.slots i ia il
  have si := tr.height.1 i ia
  constructor
  · rintro c n j u v nj ⟨k,xk,ku⟩ ⟨h,yh,hv⟩
    have ja := si j (ladderRankBelow tr.ladder nj)
    obtain ⟨Z,jz⟩ := total l.names.1 ja
    obtain ⟨W,jw⟩ := total m.names.1 ja
    obtain ⟨d,f,g⟩ := c.rules l m
    obtain ⟨b,bx,by'⟩ := track_matching ld (Rule.at_limit tr.branch il xk f)
      (Rule.at_limit tr.branch il yh g) nj ku hv jz jw
    exact ⟨Z,W,b,jz,jw,bx,by'⟩
  · intro match'
    obtain ⟨C,ic⟩ := total tr.carriers ia
    obtain ⟨R,pr,r⟩ := tr.steps i C ic
    obtain ⟨k,xk⟩ := total tr.branch.1 xa
    obtain ⟨h,yh⟩ := total tr.branch.1 ya
    rcases r with ⟨z,_⟩|⟨j,_,sj,_⟩|⟨_,D,dd,pow⟩
    · exact (il.1 z).elim
    · exact (il.2 ⟨j,sj⟩).elim
    · have ed := ext H fun n => (dd n).trans (ld n).symm
      subst D
      obtain ⟨d,prod,left,right⟩ := paired_track (R := R) (q := q) H tr.ladder ld
        (tr.branch.2 x k xk).1 (tr.branch.2 y h yh).1 si l.names.1 m.names.1 l.frame hp
        (fun j Z _ jz => (l.sound j Z jz).1) (by
          intro n j u v Z W nj ku hv jz jw
          have ji := ladderRankBelow tr.ladder nj
          obtain ⟨D,jd⟩ := total tr.carriers (si j ji)
          have c := match' n j u v nj ⟨k,xk,ku⟩ ⟨h,yh,hv⟩
          obtain ⟨b,bd,bu,bv⟩ := c.read tr l m jz jw jd
          exact ⟨D,b,(valPast pr).mpr ⟨ji,jd⟩,bd,bu,bv⟩)
      exact Common.make ia xa ya l m hp hq ⟨C,ic,(pow d).mpr prod⟩
        (Or.inr (Or.inr ⟨il,k,xk,left⟩)) (Or.inr (Or.inr ⟨il,h,yh,right⟩))

end IU4101CodedForce.Ground

