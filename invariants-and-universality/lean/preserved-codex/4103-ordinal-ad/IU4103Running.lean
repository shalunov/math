import IU4103Compare
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

def boundedOn (j S b : V) := ∀ i v : V, i ∈ S → val j i v → sub v b
def small (J t S : V) := ∀ j : V, j ∈ J → ∃ b : V, b ∈ t ∧ boundedOn j S b
def observed (J t f n x : V) := ∃ T k : V, val f T k ∧ k ∈ n ∧ small J t T ∧ x ∈ T
def running (J t f θ n U : V) := ∀ x : V, x ∈ U ↔ x ∈ θ ∧ observed J t f n x

def subF (a b : Nat) : F :=
  (.all (.imp (.mem 0 (a+1)) (.mem 0 (b+1))))

theorem subS (s : Nat → V) (a b : Nat) :
    sat (subF a b) s ↔ sub (s a) (s b) := by
  simp only [subF,sub,sat,push]

def boundedOnF (j S b : Nat) : F :=
  (.all (.all (.imp (.mem 1 (S+2)) (.imp (valF (j+2) 1 0) (subF 0 (b+2))))))

theorem boundedOnS (s : Nat → V) (j S b : Nat) :
    sat (boundedOnF j S b) s ↔ boundedOn (s j) (s S) (s b) := by
  simp only [boundedOnF,boundedOn,sat,valS,subS,push]

def smallF (J t S : Nat) : F :=
  (.all (.imp (.mem 0 (J+1)) (ex (both (.mem 0 (t+2)) (boundedOnF 1 (S+2) 0)))))

theorem smallS (s : Nat → V) (J t S : Nat) :
    sat (smallF J t S) s ↔ small (s J) (s t) (s S) := by
  simp only [smallF,small,sat,exS,andS,boundedOnS,push]

def observedF (J t f n x : Nat) : F :=
  (ex (ex (both (valF (f+2) 1 0) (both (.mem 0 (n+2)) (both (smallF (J+2) (t+2) 1) (.mem (x+2) 1))))))

theorem observedS (s : Nat → V) (J t f n x : Nat) :
    sat (observedF J t f n x) s ↔ observed (s J) (s t) (s f) (s n) (s x) := by
  simp only [observedF,observed,exS,andS,valS,sat,smallS,push]

def runningF (J t f θ n U : Nat) : F :=
  (.all (iffF (.mem 0 (U+1)) (both (.mem 0 (θ+1)) (observedF (J+1) (t+1) (f+1) (n+1) 0))))

theorem runningS (s : Nat → V) (J t f θ n U : Nat) :
    sat (runningF J t f θ n U) s ↔ running (s J) (s t) (s f) (s θ) (s n) (s U) := by
  simp only [runningF,running,sat,iffS,andS,observedS,push]


theorem runningSequence (H : ZF V) (J t f θ w : V) :
    ∃ B, fam B (el w) ∧ ∀ n U, val B n U ↔ n ∈ w ∧ running J t f θ n U := by
  refine makeGraph (A := el w) (B := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (running J t f θ)
    (ex (both (pairF 1 2 0) (runningF 3 4 5 6 2 0)))
    (push J (push t (push f (fun _ => θ))))
    (by intros; simp only [exS,andS,pairS,runningS,push])
    (fun _ _ _ _ => trivial) ?_
  intro n _
  obtain ⟨U,h⟩ := sep H θ (observed J t f n) (observedF 1 2 3 4 0)
    (push J (push t (push f (fun _ => n)))) (by intro; simp only [observedS,push])
  exact ⟨U,fun V' => ⟨fun k => ext H fun z => (k z).trans (h z).symm,
    fun e => e.symm ▸ h⟩⟩

theorem runningMono {J t f θ n m U W : V} (h : running J t f θ n U)
    (k : running J t f θ m W) (s : sub n m) : sub U W := by
  intro x hx
  obtain ⟨q,T,i,v,l,a,r⟩ := (h x).mp hx
  exact (k x).mpr ⟨q,T,i,v,s _ l,a,r⟩

theorem runningSucc (H : ZF V) {J t f θ n m U W : V} (ht : ord t)
    (inj : ∀ x y z : V, val f x z → val f y z → x = y)
    (h : running J t f θ n U) (k : running J t f θ m W)
    (sm : succ n m) (b : small J t U) : small J t W := by
  intro j hj
  obtain ⟨u,hu,bu⟩ := b j hj
  by_cases fresh : ∃ T, val f T n ∧ small J t T
  · obtain ⟨T,v,a⟩ := fresh
    obtain ⟨d,hd,bd⟩ := a j hj
    obtain ⟨c,hc,uc,dc⟩ := upperPair H ht hu hd
    refine ⟨c,hc,?_⟩
    intro x y hx hy z hz
    obtain ⟨q,S,i,e,l,r,g⟩ := (k x).mp hx
    rcases (sm i).mp l with p|p
    · exact uc z (bu x y ((h x).mpr ⟨q,S,i,e,p,r,g⟩) hy z hz)
    · subst i
      exact dc z (bd x y ((inj S T n e v) ▸ g) hy z hz)
  · refine ⟨u,hu,?_⟩
    intro x y hx hy
    obtain ⟨q,S,i,e,l,r,g⟩ := (k x).mp hx
    rcases (sm i).mp l with p|p
    · exact bu x y ((h x).mpr ⟨q,S,i,e,p,r,g⟩) hy
    · subst i
      exact (fresh ⟨S,e,r⟩).elim

theorem runningSmall (H : ZF V) {J t f θ w B : V} (ht : ord t) (ht0 : ¬ void t)
    (hw : omega w) (inj : ∀ x y z : V, val f x z → val f y z → x = y)
    (b : fam B (el w)) (k : ∀ n U, val B n U ↔ n ∈ w ∧ running J t f θ n U) :
    ∀ n U, val B n U → small J t U := by
  obtain ⟨D,d⟩ := sep H w (fun n => ∃ U, val B n U ∧ small J t U)
    (ex (both (valF 2 1 0) (smallF 3 4 0))) (push B (push J (fun _ => t)))
    (by intro; simp only [exS,andS,valS,smallS,push])
  have ind : induct D := by
    constructor
    · obtain ⟨z,hz,vz⟩ := hw.1.1
      obtain ⟨U,hU⟩ := total b hz
      obtain ⟨c,hc,_⟩ := H.2.1 t ht0
      refine ⟨z,(d z).mpr ⟨hz,U,hU,?_⟩,vz⟩
      intro j _
      refine ⟨c,hc,?_⟩
      intro x y hx
      obtain ⟨_,_,i,_,h,_⟩ := (((k z U).mp hU).2 x).mp hx
      exact (vz i h).elim
    · intro n hn
      obtain ⟨nw,U,hU,u⟩ := (d n).mp hn
      obtain ⟨m,mw,s⟩ := hw.1.2 n nw
      obtain ⟨W,hW⟩ := total b mw
      exact ⟨m,(d m).mpr ⟨mw,W,hW,runningSucc H ht inj
        ((k n U).mp hU).2 ((k m W).mp hW).2 s u⟩,s⟩
  intro n U hU
  obtain ⟨_,W,hW,sm⟩ := (d n).mp (hw.2 D ind n ((k n U).mp hU).1)
  exact (unique b hW hU) ▸ sm
end IU4103
