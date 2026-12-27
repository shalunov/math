import IU4102RestrictedQuotient
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def IndicatorAt (w z o k x : V) : Prop :=
  fam x (el w) ∧ ∀ n b, val x n b ↔ n ∈ w ∧ ((n = k ∧ b = o) ∨ (n ≠ k ∧ b = z))

def indicatorAtF (w z o k x : Nat) : F :=
  both (rankFamF w x) <| .all <| .all <| iffF (valF (x+2) 1 0) <| both (.mem 1 (w+2)) <|
    alt (both (.eq 1 (k+2)) (.eq 0 (o+2))) (both (.imp (.eq 1 (k+2)) .bot) (.eq 0 (z+2)))

theorem indicatorAtS (s : Nat → V) (w z o k x : Nat) :
    sat (indicatorAtF w z o k x) s ↔ IndicatorAt (s w) (s z) (s o) (s k) (s x) := by
  simp only [indicatorAtF,IndicatorAt,andS,rankFamS,sat,iffS,valS,orS,push,Ne,Not]

theorem binaryIndicators (H : ZF V) (w : V) (z o : V) (zz : void z) (so : succ z o) :
    ∃ F', graph F' (el w) (fun x => graph x (el w) Bits) ∧ inj F' := by
  obtain ⟨F',g,e⟩ := makeGraph (A := el w) (B := fun x => graph x (el w) Bits)
    H ⟨w,fun _ => Iff.rfl⟩ (IndicatorAt w z o)
    (ex (both (pairF 1 2 0) (indicatorAtF 3 4 5 2 0))) (push w (push z fun _ => o))
    (by intros; simp only [exS,andS,pairS,indicatorAtS,push]) (by
      intro k x _ h
      refine retype h.1 ?_
      intro n b nb
      rcases ((h.2 n b).mp nb).2 with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact .inr ⟨z,zz,so⟩
      · exact .inl zz) (by
      intro k _
      obtain ⟨x,gx,ex'⟩ := makeGraph (A := el w) (B := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
        (fun n b => (n = k ∧ b = o) ∨ (n ≠ k ∧ b = z))
        (ex (both (pairF 1 2 0) (alt (both (.eq 2 3) (.eq 0 4))
          (both (.imp (.eq 2 3) .bot) (.eq 0 5))))) (push k (push o fun _ => z))
        (by intros; simp only [exS,pairS,andS,orS,sat,push,Ne,Not])
        (fun _ _ _ _ => trivial) (by
          intro n _
          by_cases h : n = k
          · exact ⟨o,by intro b; simp [h]⟩
          · exact ⟨z,by intro b; simp [h]⟩)
      exact ⟨x,fun y => ⟨fun hy => graphValUnique H hy.1 gx fun n b =>
        (hy.2 n b).trans (ex' n b).symm,fun h => h.symm ▸
          (show IndicatorAt w z o k x from ⟨gx,ex'⟩)⟩⟩)
  refine ⟨F',g,?_⟩
  intro k l x kx lx
  obtain ⟨kw,h⟩ := (e k x).mp kx
  have ko := (h.2 k o).mpr ⟨kw,.inl ⟨rfl,rfl⟩⟩
  have zo := succMem so
  exact (((((e l x).mp lx).2.2 k o).mp ko).2).elim And.left
    fun bad => (zz z (bad.2 ▸ zo)).elim

def CleanData (w a D : V) : Prop :=
  RawAddressData w a D ∧ ∀ i f, val D i f →
    (void i → inj f) ∧ ((∃ j, succ j i) → ∀ k U, val f k U → two U k k) ∧ (lim i → inj f)

theorem cleanDataExists (H : ZF V) {w : V} (hw : omega w) (a : V) : ∃ D, CleanData w a D := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,_,so⟩ := hw.1.2 z zw
  obtain ⟨B,gb,ib⟩ := binaryIndicators H w z o zz so
  obtain ⟨S,gs,es⟩ := makeGraph (A := el w) (B := fun U => sub U w)
    H ⟨w,fun _ => Iff.rfl⟩ (fun k U => two U k k)
    (ex (both (pairF 1 2 0) (twoF 0 2 2))) (fun _ => w)
    (by intros; simp only [exS,andS,pairS,twoS,push]) (by
      intro k U kw tu y yu
      exact (((tu y).mp yu).elim id id).symm ▸ kw) (by
      intro k _
      obtain ⟨r,tr⟩ := H.2.2.2.1 k k
      exact ⟨r,fun s => ⟨fun ts => ext H fun x => (ts x).trans (tr x).symm,fun h => h.symm ▸ tr⟩⟩)
  obtain ⟨T,gt,et⟩ := makeGraph (A := el w) (B := fun p => maps p w w)
    H ⟨w,fun _ => Iff.rfl⟩ (ConstantRead w)
    (ex (both (pairF 1 2 0) (constantReadF 3 2 0))) (fun _ => w)
    (by intros; simp only [exS,andS,pairS,constantReadS,push]) (by
      intro k p kw pk
      exact retype pk.1 (fun n t nt => (unique pk.1 nt (pk.2 n (typed pk.1 nt).1)).symm ▸ kw))
    (fun k _ => constantReadExists H w k)
  have it : inj T := fun k l p kp lp =>
    unique (typed gt kp).2 (((et k p).mp kp).2.2 z zw) (((et l p).mp lp).2.2 z zw)
  obtain ⟨D,gd,ed⟩ := makeGraph (A := el a) (B := fun _ => True) H ⟨a,fun _ => Iff.rfl⟩
    (fun i f => (void i → f = B) ∧ ((∃ j, succ j i) → f = S) ∧ (lim i → f = T))
    (ex <| both (pairF 1 2 0) <| both (.imp (voidF 2) (.eq 0 3)) <|
      both (.imp (ex (succF 0 3)) (.eq 0 4)) (.imp (limF 2) (.eq 0 5)))
    (push B (push S fun _ => T))
    (by intros; simp only [exS,andS,pairS,voidS,succS,limS,sat,push]) (fun _ _ _ _ => trivial) (by
      intro i _
      by_cases v : void i
      · have ns : ¬ ∃ j, succ j i := fun ⟨j,s⟩ => v j (succMem s)
        have nl : ¬ lim i := fun l => l.1 v
        exact ⟨B,by intro f; simp [v,ns,nl]⟩
      by_cases e : ∃ j, succ j i
      · have nl : ¬ lim i := fun l => l.2 e
        exact ⟨S,by intro f; simp [v,e,nl]⟩
      · have l : lim i := ⟨v,e⟩
        exact ⟨T,by intro f; simp [v,e,l]⟩)
  refine ⟨D,⟨gd,?_,?_,?_⟩,?_⟩
  · intro i f v vi
    exact (((ed i f).mp v).2.1 vi).symm ▸ gb
  · intro i j f v sj
    exact (((ed i f).mp v).2.2.1 ⟨j,sj⟩).symm ▸ gs
  · intro i f v li
    exact (((ed i f).mp v).2.2.2 li).symm ▸ gt
  · intro i f v
    obtain ⟨_,b,s,t⟩ := (ed i f).mp v
    exact ⟨fun vi => (b vi).symm ▸ ib,fun si k U kU => ((es k U).mp (s si ▸ kU)).2,
      fun li => (t li).symm ▸ it⟩

end IU4102.Native
