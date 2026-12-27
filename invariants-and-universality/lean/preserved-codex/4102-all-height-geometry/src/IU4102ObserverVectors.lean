import IU4102ObserverLex
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

def ChartBit (F₀ t p q x i : V) : Prop :=
  ∃ f u v, val F₀ i f ∧ val p x u ∧ val q x v ∧ Observed t f u v

def chartBitF (F₀ t p q x i : Nat) : F :=
  ex (ex (ex (both (valF (F₀+3) (i+3) 2) (both (valF (p+3) (x+3) 1)
    (both (valF (q+3) (x+3) 0) (observedF (t+3) 2 1 0))))))

theorem chartBitS (s : Nat → V) (F₀ t p q x i : Nat) :
    sat (chartBitF F₀ t p q x i) s ↔
      ChartBit (s F₀) (s t) (s p) (s q) (s x) (s i) := by
  simp only [chartBitF,ChartBit,exS,andS,valS,observedS,push]

def ChartVector (θ F₀ t p q x A : V) : Prop :=
  ∀ i, i ∈ A ↔ i ∈ θ ∧ ChartBit F₀ t p q x i

def chartVectorF (θ F₀ t p q x A : Nat) : F :=
  .all (iffF (.mem 0 (A+1)) (both (.mem 0 (θ+1))
    (chartBitF (F₀+1) (t+1) (p+1) (q+1) (x+1) 0)))

theorem chartVectorS (s : Nat → V) (θ F₀ t p q x A : Nat) :
    sat (chartVectorF θ F₀ t p q x A) s ↔
      ChartVector (s θ) (s F₀) (s t) (s p) (s q) (s x) (s A) := by
  simp only [chartVectorF,ChartVector,sat,iffS,andS,chartBitS,push]


theorem chartGraph (H : ZF V) (w θ F₀ t p q : V) :
    ∃ c, graph c (RealStream w) (fun U => sub U θ) ∧
      ∀ x A, val c x A ↔ RealStream w x ∧ ChartVector θ F₀ t p q x A := by
  refine codedGraph H (graphSpace H w w) (ChartVector θ F₀ t p q)
    (chartVectorF 2 3 4 5 6 1 0) (push θ (push F₀ (push t (push p fun _ => q))))
    (by intros; simp only [chartVectorS,push]) ?_
  intro x _
  obtain ⟨A,e⟩ := sep H θ (ChartBit F₀ t p q x) (chartBitF 1 2 3 4 5 0)
    (push F₀ (push t (push p (push q fun _ => x)))) (by intro; simp only [chartBitS,push])
  exact ⟨A,fun i ia => ((e i).mp ia).1,fun B =>
    ⟨fun h => ext H fun i => (h i).trans (e i).symm,fun eq => eq.symm ▸ e⟩⟩

def RawChart (w X p q : V) : Prop :=
  graph p (RealStream w) (el X) ∧ graph q (RealStream w) (el X)

def RawMatch (R a p q x y : V) : Prop :=
  ∀ u v, val p x u → val q y v → meet R a u v

theorem vectorRead (ls : MapList X R a θ F₀) (ch : RawChart w X p q)
    (vec : ChartVector θ F₀ t p q x A) (xu : val p x u) (xv : val q x v) (fi : val F₀ i f) :
    i ∈ A ↔ Observed t f u v := by
  refine (vec i).trans ⟨?_,fun ok => ⟨(typed ls.1 fi).1,f,u,v,fi,xu,xv,ok⟩⟩
  rintro ⟨_,f',u',v',fi',xu',xv',ok⟩
  have ef := unique ls.1 fi' fi
  have eu := unique ch.1 xu' xu
  have ev := unique ch.2 xv' xv
  subst f'; subst u'; subst v'
  exact ok

theorem transportObserved {u' v' : V}
    (c : graph t (el X) (cls (el X) (meet R a)))
    (ker : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y))
    (ux : u ∈ X) (vx : v ∈ X) (ux' : u' ∈ X) (vx' : v' ∈ X)
    (mu : meet R a u u') (mv : meet R a v v') :
    Observed t f u v ↔ Observed t f u' v' := by
  obtain ⟨A,ua,ua'⟩ := (ker u u' ux ux').mpr mu
  obtain ⟨B,vb,vb'⟩ := (ker v v' vx vx').mpr mv
  have test {i j : V} (ia : val t i A) (jb : val t j B) :
      Observed t f i j ↔ kernel f A B := by
    refine ⟨?_,fun ⟨z,az,bz⟩ => ⟨A,B,z,ia,jb,az,bz⟩⟩
    rintro ⟨U,V',z,iu,jv,uz,vz⟩
    exact ⟨z,(unique c iu ia) ▸ uz,(unique c jv jb) ▸ vz⟩
  exact (test ua vb).trans (test ua' vb').symm

theorem vectorTransport {p' q' : V}
    (c : graph t (el X) (cls (el X) (meet R a)))
    (ker : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y))
    (ls : MapList X R a θ F₀) (ch : RawChart w X p q) (ch' : RawChart w X p' q')
    (gx : RealStream w x) (gy : RealStream w y)
    (mu : RawMatch R a p p' x y) (mv : RawMatch R a q q' x y)
    (vec : ChartVector θ F₀ t p q x A) : ChartVector θ F₀ t p' q' y A := by
  obtain ⟨u,xu⟩ := total ch.1 gx
  obtain ⟨v,xv⟩ := total ch.2 gx
  obtain ⟨u',yu⟩ := total ch'.1 gy
  obtain ⟨v',yv⟩ := total ch'.2 gy
  intro i
  have same {f : V} : Observed t f u v ↔ Observed t f u' v' :=
    transportObserved c ker (typed ch.1 xu).2 (typed ch.2 xv).2
      (typed ch'.1 yu).2 (typed ch'.2 yv).2 (mu u u' xu yu) (mv v v' xv yv)
  constructor
  · intro ia
    have it := ((vec i).mp ia).1
    obtain ⟨f,fi⟩ := total ls.1 it
    exact ⟨it,f,u',v',fi,yu,yv,same.mp ((vectorRead ls ch vec xu xv fi).mp ia)⟩
  · rintro ⟨_,f,U,V',fi,yU,yV,ok⟩
    have eu := unique ch'.1 yU yu
    have ev := unique ch'.2 yV yv
    subst U; subst V'
    exact (vectorRead ls ch vec xu xv fi).mpr (same.mpr ok)


end IU4102.Native
