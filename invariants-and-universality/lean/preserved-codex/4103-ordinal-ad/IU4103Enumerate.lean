import IU4103Alphabet
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}

theorem childUnique (H : ZF V) (trn : turns w t) (m : EvenMap w t d)
    (g : maps f i B) (u : branchStep w d i f p) (v : branchStep w d i f q) :
    p = q := by
  obtain ⟨a,b,h,k,y,ab,ay,hk,ch⟩ := u
  obtain ⟨c,e,l,j,z,ce,cz,lj,cl⟩ := v
  have same (eq : b = e) : h = l ∧ y = z ∧ k = j := by
    subst e
    have ac := m.inj _ _ _ ab ce
    subst c
    obtain ⟨rfl,rfl⟩ := atNodeInj g ay cz
    exact ⟨rfl,rfl,domEq H hk lj⟩
  have sep' {x y : V} (xt : x ∈ t) (yt : y ∈ t) (s : succ x y) : False :=
    ((trn.2 _ (trn.1 _ xt)).2 y s).mp yt xt
  rcases ch with ⟨bi,r,yr,rp⟩|⟨⟨a',ba,ai⟩,r,u,rh,vu,rp⟩
  · rcases cl with ⟨ei,s,zs,sq⟩|⟨⟨a',ea,ai⟩,_⟩
    · obtain ⟨rfl,rfl,rfl⟩ := same (predEq H bi ei)
      exact pairEq H rp (succEq H zs yr ▸ sq)
    · have eq := predEq H ai bi
      subst a'
      exact (sep' (m.even _ _ ce) (m.even _ _ ab) ea).elim
  · rcases cl with ⟨ei,_⟩|⟨⟨c',ec,ci⟩,s,v,sl,vv,sq⟩
    · have eq := predEq H ai ei
      subst a'
      exact (sep' (m.even _ _ ab) (m.even _ _ ce) ba).elim
    · have eq := predEq H ci ai
      subst c'
      obtain ⟨rfl,rfl,rfl⟩ := same (predEq H ba ec)
      have rs := appendEq H rh sl
      have uv := emptyEq H vu vv
      subst s v
      exact pairEq H rp sq

def expand (w d B p i f q : V) := branchStep w d i f q ∨
    ((¬ ∃ r, r ∈ B ∧ branchStep w d i f r) ∧ q = p)
def expandF (w d B p i f q : Nat) : F :=
  (alt (branchStepF w d i f q) (both (.imp (ex (both (.mem 0 (B+1)) (branchStepF (w+1) (d+1) (i+1) (f+1) 0))) (.bot)) (.eq q p)))

theorem expandS (env : Nat → V) (w d B p i f q : Nat) :
    sat (expandF w d B p i f q) env ↔ expand (env w) (env d) (env B) (env p) (env i) (env f) (env q) := by
  simp only [expandF,expand,Not,orS,branchStepS,andS,sat,exS,push]

def catalogue (w f : V) := ∀ h y, history w h → y ∈ w → ∃ n, atNode f n h y

theorem nodesRun (H : ZF V) (hw : omega w) (trn : turns w t) (m : EvenMap w t d)
    (zz : z ∈ w) (vz : void z) (nB : ∀ p, p ∈ B ↔ node w p) :
    ∃ f, maps f w B ∧ atNode f z z z ∧
      ∀ i, i ∈ w → ∀ p, p ∈ B → branchStep w d i f p → val f i p := by
  have ow := omegaOrd H hw
  obtain ⟨p,q⟩ := pairExists H z z
  have gz : maps z z w := ⟨fun x h => (vz x h).elim,fun x h => (vz x h).elim⟩
  have pb := (nB p).mpr ⟨z,z,⟨z,zz,gz⟩,zz,q⟩
  have fn : stepFn (expand w d B p) w B := by
    intro i _ h g
    by_cases yes : ∃ r, r ∈ B ∧ branchStep w d i h r
    · obtain ⟨r,rb,a'⟩ := yes
      exact ⟨r,rb,fun _ _ => ⟨fun a => a.elim (fun h' => childUnique H trn m g h' a')
        (fun u => (u.1 ⟨r,rb,a'⟩).elim),fun e => .inl (e.symm ▸ a')⟩⟩
    · exact ⟨p,pb,fun x xb => ⟨fun a => a.elim (fun b' => (yes ⟨x,xb,b'⟩).elim)
        And.right,fun e => .inr ⟨yes,e⟩⟩⟩
  obtain ⟨f,g,r⟩ := play H ow _ (expandF 3 4 5 6 2 1 0)
    (push w (push d (push B (fun _ => p)))) (by intros; simp only [expandS,push]) fn
  refine ⟨f,g,?_,?_⟩
  · obtain ⟨x,v⟩ := total g zz
    obtain ⟨h,k⟩ := pastExists H f z
    rcases r z zz h k x v with ⟨n,_,_,_,_,_,⟨_,a',_⟩,_⟩|⟨_,e⟩
    · exact (vz n ((valPast k).mp a').1).elim
    · exact ⟨p,e ▸ v,q⟩
  · rintro i iw x xb ⟨n,y,h,k,v,ny,⟨q',nq,pq⟩,hk,ch⟩
    obtain ⟨u,l⟩ := pastExists H f i
    have ni : n ∈ i := by
      rcases ch with ⟨s,_⟩|⟨⟨j,s,b'⟩,_⟩
      · exact (s n).mpr (m.high _ _ ny)
      · exact (b' n).mpr (.inl ((s n).mpr (m.high _ _ ny)))
    have u' : branchStep w d i u x :=
      ⟨n,y,h,k,v,ny,⟨q',(valPast l).mpr ⟨ni,nq⟩,pq⟩,hk,ch⟩
    obtain ⟨y',vy⟩ := total g iw
    rcases r i iw u l y' vy with a'|a'
    · exact childUnique H trn m (pastMaps g (ow.1 i iw) l) a' u' ▸ vy
    · exact (a'.1 ⟨x,xb,u'⟩).elim

theorem enumerateNodes (H : ZF V) (hw : omega w) (trn : turns w t) :
    ∃ f B, maps f w B ∧ catalogue w f := by
  have ow := omegaOrd H hw
  obtain ⟨z,zw,vz⟩ := hw.1.1
  obtain ⟨d,m⟩ := evenMap H hw trn
  obtain ⟨B,b'⟩ := nodesExist H ow
  obtain ⟨f,g,root,next⟩ := nodesRun H hw trn m zw vz b'
  have step {i h y : V} (iw : i ∈ w) (gh : maps h i w) (_yw : y ∈ w)
      (seen : ∃ n, atNode f n h y) (j : V) (s : succ y j) (jw : j ∈ w) :
      ∃ n, atNode f n h j := by
    obtain ⟨n,u⟩ := seen
    obtain ⟨p,v,e0⟩ := u
    obtain ⟨x,vx⟩ := total m.map (typed g v).1
    obtain ⟨k,kw,sk⟩ := hw.1.2 x (typed m.map vx).2
    obtain ⟨q,e⟩ := pairExists H h j
    exact ⟨k,q,next k kw q ((b' q).mpr ⟨h,j,⟨i,iw,gh⟩,jw,e⟩)
      ⟨n,x,h,i,y,vx,⟨p,v,e0⟩,gh,.inl ⟨sk,j,s,e⟩⟩,e⟩
  have all : ∀ i, i ∈ w → ∀ h, maps h i w → ∀ y, y ∈ w → ∃ n, atNode f n h y := by
    have more {i h : V} (iw : i ∈ w) (gh : maps h i w) (hz : ∃ n, atNode f n h z) :
        ∀ y, y ∈ w → ∃ n, atNode f n h y :=
      stepInduction H hw (fun y => ∃ n, atNode f n h y) (ex (atNodeF 2 0 3 1))
        (push f (fun _ => h)) (by intro; simp only [exS,atNodeS,push])
        (fun i _ vi => (emptyEq H vz vi) ▸ hz)
        (fun _ j yw jw s seen => step iw gh yw seen j s jw)
    refine stepInduction H hw (fun i => ∀ h, maps h i w → ∀ y, y ∈ w → ∃ n, atNode f n h y)
      (.all (.imp (mapsF 0 1 2) (.all (.imp (.mem 0 3) (ex (atNodeF 5 0 2 1))))))
      (push w (fun _ => f)) (by intro; simp only [sat,mapsS,exS,atNodeS,push]) ?_ ?_
    · intro i iw vi h gh
      have vh : void h := by
        intro p ph
        obtain ⟨x,_,xi,_⟩ := gh.1 p ph
        exact vi x xi
      exact more iw gh ⟨z,(emptyEq H vz vh) ▸ root⟩
    · intro i j iw jw s prev h gh
      obtain ⟨u,y,gu,yw,a'⟩ := splitLast H gh s
      obtain ⟨n,l⟩ := prev u gu y yw
      obtain ⟨p,v,e0⟩ := l
      obtain ⟨x,vx⟩ := total m.map (typed g v).1
      obtain ⟨k,kw,sk⟩ := hw.1.2 x (typed m.map vx).2
      obtain ⟨o,ow',so⟩ := hw.1.2 k kw
      obtain ⟨q,e⟩ := pairExists H h z
      exact more jw gh ⟨o,q,next o ow' q ((b' q).mpr ⟨h,z,⟨j,jw,gh⟩,zw,e⟩)
        ⟨n,x,u,i,y,vx,⟨p,v,e0⟩,gu,.inr ⟨⟨k,sk,so⟩,h,z,a',vz,e⟩⟩,e⟩
  exact ⟨f,B,g,fun h y ⟨i,iw,gh⟩ => all i iw h gh y⟩
end IU4103
