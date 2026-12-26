import IU4103Play
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}

theorem emptyEq (H : ZF V) (a' : void a) (b' : void b) : a = b :=
  ext H fun z => ⟨fun h => (a' z h).elim, fun h => (b' z h).elim⟩

theorem turnsEq (H : ZF V) (hw : omega w) (t₁ : turns w t) (t₂ : turns w s) : t = s := by
  have eq := stepInduction H hw (fun i => i ∈ t ↔ i ∈ s)
    (iffF (.mem 0 1) (.mem 0 2)) (push t (fun _ => s))
    (by intro; simp only [iffS,sat,push])
    (fun i iw v => iff_of_true ((t₁.2 i iw).1 v) ((t₂.2 i iw).1 v))
    (fun i j iw _ h p => ((t₁.2 i iw).2 j h).trans
      ((not_congr p).trans ((t₂.2 i iw).2 j h).symm))
  exact ext H fun i => ⟨fun h => (eq i (t₁.1 i h)).mp h,fun h => (eq i (t₂.1 i h)).mpr h⟩

def twice (i h y : V) := (void i ∧ void y) ∨
  ∃ j x z, succ j i ∧ val h j x ∧ succ x z ∧ succ z y
def twiceF (i h y : Nat) : F :=
  (alt (both (voidF i) (voidF y)) (ex (ex (ex (both (succF 2 (i+3)) (both (valF (h+3) 2 1) (both (succF 1 0) (succF 0 (y+3)))))))))

theorem twiceS (env : Nat → V) (i h y : Nat) :
    sat (twiceF i h y) env ↔ twice (env i) (env h) (env y) := by
  simp only [twiceF,twice,orS,andS,voidS,exS,succS,valS,push]

structure EvenMap (w t d : V) : Prop where
  map : maps d w w
  even : ∀ i x, val d i x → x ∈ t
  high : ∀ i x, val d i x → le i x
  inj : ∀ i j x, val d i x → val d j x → i = j

theorem evenMap (H : ZF V) (hw : omega w) (trn : turns w t) : ∃ d, EvenMap w t d := by
  have ow := omegaOrd H hw
  have fn : stepFn twice w w := by
    intro i iw h g
    rcases natCases H hw i iw with vi|⟨j,_,s⟩
    · refine ⟨i,iw,fun y _ => ⟨?_,fun e => .inl ⟨vi,e.symm ▸ vi⟩⟩⟩
      rintro (⟨_,v⟩|⟨k,_,_,k',_⟩)
      · exact emptyEq H v vi
      · exact (vi k (succMem k')).elim
    · obtain ⟨x,vx⟩ := total g (succMem s)
      obtain ⟨z,zw,b⟩ := hw.1.2 x (typed g vx).2
      obtain ⟨y,yw,c⟩ := hw.1.2 z zw
      refine ⟨y,yw,fun v _ => ⟨?_,fun e => .inr ⟨j,x,z,s,vx,b,e.symm ▸ c⟩⟩⟩
      rintro (⟨vi,_⟩|⟨k,u,v',sk,ku,uv,av⟩)
      · exact (vi j (succMem s)).elim
      · have jk := predEq H s sk
        subst k
        have xu := unique g vx ku
        subst u
        have zv := succEq H b uv
        subst v'
        exact succEq H av c
  obtain ⟨d,g,k⟩ := play H ow twice (twiceF 2 1 0) (fun _ => w)
    (by intros; simp only [twiceS,push]) fn
  have pr (i x : V) (v : val d i x) : (void i ∧ void x) ∨
      ∃ j y z, succ j i ∧ val d j y ∧ succ y z ∧ succ z x := by
    obtain ⟨h,hp⟩ := pastExists H d i
    rcases k i (typed g v).1 h hp x v with e|⟨j,y,z,s,q,a',b'⟩
    · exact .inl e
    · exact .inr ⟨j,y,z,s,valSub (pastSub hp) q,a',b'⟩
  have inc : ∀ i, i ∈ w → ∀ x, val d i x → x ∈ t ∧ le i x ∧
      ∀ j y, j ∈ i → val d j y → y ∈ x := by
    refine stepInduction H hw (fun i => ∀ x, val d i x → x ∈ t ∧ le i x ∧ ∀ j y, j ∈ i → val d j y → y ∈ x) (.all (.imp (valF 2 1 0)
      (both (.mem 0 3) (both (alt (.mem 1 0) (.eq 1 0))
        (.all (.all (.imp (.mem 1 3) (.imp (valF 4 1 0) (.mem 0 2)))))))))
      (push d (fun _ => t)) (by intro; simp only [sat,valS,andS,orS,le,push]) ?_ ?_
    · intro i iw vi x vx
      rcases pr i x vx with ⟨_,v⟩|⟨j,_,_,s,_⟩
      · exact ⟨(trn.2 x (typed g vx).2).1 v,.inr (emptyEq H vi v),fun j _ h => (vi j h).elim⟩
      · exact (vi j (succMem s)).elim
    · intro i j _ _ s ih x vx
      rcases pr j x vx with ⟨v,_⟩|⟨k,y,z,sk,vy,a',b'⟩
      · exact (v i (succMem s)).elim
      have ik := predEq H s sk
      subst k
      obtain ⟨yt,iy,mx⟩ := ih y vy
      have yw := (typed g vy).2
      have xw := (typed g vx).2
      have zw := ow.1 _ xw _ (succMem b')
      have yz := succMem a'
      have zx := succMem b'
      have ox := ordMember ow xw
      have iz := (a' i).mpr iy
      refine ⟨((trn.2 z zw).2 x b').mpr (fun n => ((trn.2 y yw).2 z a').mp n yt),
        .inl ((b' j).mpr (succLt H (ordMember ow zw) s iz)),?_⟩
      intro m u mj vu
      have yx := ox.1 _ zx _ yz
      rcases (s m).mp mj with l|l
      · exact ox.1 _ yx _ (mx m u l vu)
      · subst m
        exact unique g vy vu ▸ yx
  refine ⟨d,g,fun i x v => (inc i (typed g v).1 x v).1,
    fun i x v => (inc i (typed g v).1 x v).2.1,?_⟩
  intro i j x a' b'
  have iw := (typed g a').1
  have jw := (typed g b').1
  rcases comparable H ow iw jw with (u|u)|u
  · exact (irr H x ((inc j jw x b').2.2 i x u a')).elim
  · exact u
  · exact (irr H x ((inc i iw x a').2.2 j x u b')).elim
end IU4103
