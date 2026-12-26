import IU4101Reverse
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Edit (p A J x : V) := ∃ k v u, pair p k v ∧ val A k u ∧
  ((k ∈ J ∧ v = x) ∨ (k ∉ J ∧ v = u))
def Edits (d A J x : V) := ∀ p, p ∈ d ↔ Edit p A J x

def editF (p A J x : Nat) :=
  ex (ex (ex (both (pairF (p+3) 2 1) (both (valF (A+3) 2 0)
    (alt (both (.mem 2 (J+3)) (.eq 1 (x+3)))
      (both (.imp (.mem 2 (J+3)) .bot) (.eq 1 0)))))))
theorem editS (s : Nat → V) (p A J x : Nat) :
    sat (editF p A J x) s ↔ Edit (s p) (s A) (s J) (s x) := by
  simp only [editF,Edit,exS,andS,orS,pairS,valS,sat,push,Not]

theorem editsExist (H : ZF V) {A : V} {D Y : V → Prop} (g : graph A D Y)
    (J x : V) : ∃ d, Edits d A J x ∧ fam d D := by
  let U := fun k v : V => ∃ u, val A k u ∧ ((k ∈ J ∧ v = x) ∨ (k ∉ J ∧ v = u))
  obtain ⟨d,gd,e⟩ := makeGraph (B := fun _ => True) H (graphDomain H g) U
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0)
      (alt (both (.mem 3 5) (.eq 1 6)) (both (.imp (.mem 3 5) .bot) (.eq 1 0)))))))
    (push A (push J fun _ => x))
    (by intros; simp only [U,exS,andS,orS,pairS,valS,sat,push,Not])
    (fun _ _ _ _ => trivial) (by
      intro k hk
      obtain ⟨u,m⟩ := total g hk
      by_cases b : k ∈ J
      · refine ⟨x,fun v => ⟨?_,fun h => ⟨u,m,.inl ⟨b,h⟩⟩⟩⟩
        rintro ⟨_,_,h|h⟩
        · exact h.2
        · exact (h.1 b).elim
      · refine ⟨u,fun v => ⟨?_,fun h => ⟨u,m,.inr ⟨b,h⟩⟩⟩⟩
        rintro ⟨_,p,h|h⟩
        · exact (b h.1).elim
        · exact h.2.trans (unique g p m))
  refine ⟨d,?_,gd⟩
  intro p
  constructor
  · intro hp
    obtain ⟨k,v,_,_,t⟩ := gd.1 p hp
    obtain ⟨_,u,m,n⟩ := (e k v).mp ⟨p,hp,t⟩
    exact ⟨k,v,u,t,m,n⟩
  · rintro ⟨k,v,u,t,m,n⟩
    obtain ⟨q,hq,b⟩ := (e k v).mpr ⟨(typed g m).1,u,m,n⟩
    exact (pairEq H b t) ▸ hq

theorem editsVal {d A J x k v : V} (e : Edits d A J x) (h : val d k v) :
    ∃ u, val A k u ∧ ((k ∈ J ∧ v = x) ∨ (k ∉ J ∧ v = u)) := by
  obtain ⟨p,hp,t⟩ := h
  obtain ⟨r,s,u,b,m,n⟩ := (e p).mp hp
  obtain ⟨rfl,rfl⟩ := pairInj t b
  exact ⟨u,m,n⟩

theorem editsMap (H : ZF V) {A : V} {D Y S : V → Prop} (g : graph A D Y)
    (J : V) (s : internal S) :
    ∃ r, graph r S (fun d => fam d D) ∧ ∀ x d, val r x d ↔ S x ∧ Edits d A J x := by
  apply makeGraph H s (fun x d => Edits d A J x)
    (ex (both (pairF 1 2 0) (.all (iffF (.mem 0 1) (editF 0 4 5 3)))))
    (push A fun _ => J)
    (by intros; simp only [Edits,exS,andS,pairS,iffS,editS,sat,push])
  · intro x d _ h
    obtain ⟨b,l,m⟩ := editsExist H g J x
    have db := ext H fun p => (h p).trans (l p).symm
    exact db.symm ▸ m
  · intro x _
    obtain ⟨b,l,_⟩ := editsExist H g J x
    exact ⟨b,fun d => ⟨fun h => ext H fun p => (h p).trans (l p).symm,
      fun h => h.symm ▸ l⟩⟩

theorem retype {f : V} {A B D : V → Prop} (g : graph f A B)
    (out : ∀ x y, val f x y → D y) : graph f A D := by
  refine ⟨?_,g.2⟩
  intro p hp
  obtain ⟨x,y,hx,_,m⟩ := g.1 p hp
  exact ⟨x,y,hx,out x y ⟨p,hp,m⟩,m⟩

theorem quotientLift (H : ZF V) {w a L C E Q j i r : V}
    (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (ja : le j a) (ia : le i a) (pj : ¬ void j) (pi : ¬ void i)
    (gr : graph r (row C j) (row C i))
    (red : ∀ x y u v, val r x u → val r y v → (rel E j x y ↔ rel E i u v)) :
    emb (row Q j) (row Q i) := by
  obtain ⟨p,gp,sp,kp,_⟩ := quotientMap H tw lad ha ja pj
  obtain ⟨q,gq,_,kq,_⟩ := quotientMap H tw lad ha ia pi
  obtain ⟨f,gf,e⟩ := chain H gr gq
  have ker (x y : V) (hx : row C j x) (hy : row C j y) :
      kernel p x y ↔ kernel f x y := by
    obtain ⟨u,xu⟩ := total gr hx
    obtain ⟨v,yv⟩ := total gr hy
    refine (kp x y hx hy).trans ((red x y u v xu yv).trans
      ((kq u v (typed gr xu).2 (typed gr yv).2).symm.trans ?_))
    constructor
    · rintro ⟨z,h,k⟩
      exact ⟨z,(e x z).mpr ⟨u,xu,h⟩,(e y z).mpr ⟨v,yv,k⟩⟩
    · rintro ⟨z,h,k⟩
      obtain ⟨u',l,m⟩ := (e x z).mp h
      obtain ⟨v',n,o⟩ := (e y z).mp k
      exact ⟨z,(unique gr l xu) ▸ m,(unique gr n yv) ▸ o⟩
  obtain ⟨d,gd,b⟩ := descend H (rowSet tw.2.2.1 ja) gp sp gf (by
    rintro x y ⟨z,l,m⟩
    exact (ker x y (typed gp l).1 (typed gp m).1).mp ⟨z,l,m⟩)
  refine ⟨d,gd,?_⟩
  intro A B t l m
  obtain ⟨x,hx,a'⟩ := (b A t).mp l
  obtain ⟨y,hy,b'⟩ := (b B t).mp m
  exact (kerEq gp hx hy).mp ((ker x y (typed gp hx).1 (typed gp hy).1).mpr ⟨t,a',b'⟩)

theorem nextRow (H : ZF V) {w a L C E Q i j : V}
    (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a) (hw : omega w)
    (ia : le i a) (ji : succ j i) (pj : ¬ void j) (base : ∃ x, row C i x) :
    emb (row Q j) (row Q i) := by
  have jm := (ji j).mpr (.inr rfl)
  have ja : le j a := .inl (subOfLe ha ia j jm)
  have pi : ¬ void i := fun h => h j jm
  obtain ⟨A,hA⟩ := base
  have g : graph A (el w) (row C j) := by
    rcases ((tw.2.2.2 i ia).1 A).mp hA with h|⟨k,hk,kA⟩|h
    · exact (pi h.1).elim
    · exact (succUniq H hk ji) ▸ kA
    · exact (h.1.2 ⟨j,ji⟩).elim
  obtain ⟨r,gr,er⟩ := editsMap H g w (rowSet tw.1 ja)
  have out (x d k v : V) (h : val r x d) (l : val d k v) : v = x := by
    obtain ⟨_,m,e|e⟩ := editsVal ((er x d).mp h).2 l
    · exact e.2
    · exact (e.1 (typed g m).1).elim
  have gc := retype (D := row C i) gr (by
    intro x d v
    exact ((tw.2.2.2 i ia).1 d).mpr (.inr (.inl ⟨j,ji,retype (typed gr v).2
      (fun k y u => (out x d k y v u).symm ▸ (typed gr v).1)⟩)))
  apply quotientLift H tw lad ha ja ia pj pi gc
  intro x y u v xu yv
  obtain ⟨n,hn,_⟩ := hw.1.1
  obtain ⟨m,um⟩ := total (typed gr xu).2 hn
  obtain ⟨k,vk⟩ := total (typed gr yv).2 hn
  have ux : val u n x := (out _ _ _ _ xu um) ▸ um
  have vy : val v n y := (out _ _ _ _ yv vk) ▸ vk
  constructor
  · intro h
    refine (relSame H tw ia).mpr ⟨(typed gc xu).2,(typed gc yv).2,
      .inr (.inl ⟨j,ji,?_,?_⟩)⟩
    · exact fun p d m' => ⟨n,y,vy,(out _ _ _ _ xu m').symm ▸ h⟩
    · exact fun p d m' => ⟨n,x,ux,(out _ _ _ _ yv m').symm ▸
        (towerEquiv H tw lad ha ja).2.1 x y h⟩
  · intro h
    rcases ((relSame H tw ia).mp h).2.2 with m'|⟨t,ht,f,_⟩|m'
    · exact (pi m'.1).elim
    · have e := succUniq H ht ji
      subst t
      obtain ⟨p,d,l,o⟩ := f n x ux
      exact (out _ _ _ _ yv l) ▸ o
    · exact (m'.1.2 ⟨j,ji⟩).elim

end IU4101
