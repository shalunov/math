import IU4101Evaluation
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U]

/-- Membership embedding whose image is transitive *in V*. Neither
side is assumed to be an externally well-founded model. -/
structure Initial (i : U → V) : Prop where
  one : ∀ x y, i x = i y → x = y
  down : ∀ y z, z ∈ i y ↔ ∃ x, x ∈ y ∧ i x = z

namespace Initial
variable {i : U → V}

theorem mem (J : Initial i) (x y : U) : i x ∈ i y ↔ x ∈ y := by
  refine (J.down y (i x)).trans ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨z,h,e⟩
  exact J.one _ _ e ▸ h

theorem pairUp (J : Initial i) {p x y : U} (p0 : pair p x y) :
    pair (i p) (i x) (i y) := by
  have twoUp (a b c : U) (h : two a b c) : two (i a) (i b) (i c) := by
    intro z
    refine (J.down a z).trans ⟨?_,?_⟩
    · rintro ⟨u,m,rfl⟩
      exact ((h u).mp m).elim (fun e => .inl (congrArg i e)) (fun e => .inr (congrArg i e))
    · rintro (e|e)
      · exact ⟨b,(h b).mpr (.inl rfl),e.symm⟩
      · exact ⟨c,(h c).mpr (.inr rfl),e.symm⟩
  obtain ⟨a,b,l,m,n⟩ := p0
  exact ⟨i a,i b,twoUp _ _ _ l,twoUp _ _ _ m,twoUp _ _ _ n⟩

theorem valUp (J : Initial i) {M x y : U} (m : val M x y) : val (i M) (i x) (i y) := by
  obtain ⟨p,h,k⟩ := m
  exact ⟨i p,(J.mem p M).mpr h,J.pairUp k⟩

theorem valDown (J : Initial i) {w M : U} {x y : V} (m : Matrix w M)
    (h : val (i M) x y) : ∃ a b, val M a b ∧ i a = x ∧ i b = y := by
  obtain ⟨p,hp,k⟩ := h
  obtain ⟨r,hr,e⟩ := (J.down M p).mp hp
  subst p
  obtain ⟨a,b,_,_,t⟩ := m r hr
  obtain ⟨l,n⟩ := pairInj (J.pairUp t) k
  exact ⟨a,b,⟨r,hr,t⟩,l,n⟩

theorem matrixUp (J : Initial i) {w M : U} (m : Matrix w M) : Matrix (i w) (i M) := by
  intro p hp
  obtain ⟨r,h,e⟩ := (J.down M p).mp hp
  subst p
  obtain ⟨x,y,hx,hy,g⟩ := m r h
  exact ⟨i x,i y,(J.mem x w).mpr hx,(J.mem y w).mpr hy,J.pairUp g⟩

theorem subUp (J : Initial i) {d w : U} (h : sub d w) : sub (i d) (i w) := by
  intro x hx
  obtain ⟨r,m,e⟩ := (J.down d x).mp hx
  subst x
  exact (J.mem r w).mpr (h r m)

theorem foundedDown (J : Initial i) {w E : U} (wf : Founded (i w) (i E)) :
    Founded w E := by
  intro d sub' ne
  obtain ⟨x,hx,l⟩ := wf (i d) (J.subUp sub')
    (fun v => ne fun y hy => v (i y) ((J.mem y d).mpr hy))
  obtain ⟨r,m,e⟩ := (J.down d x).mp hx
  subst x
  exact ⟨r,m,fun j u h => l (i j) (J.valUp u) ((J.mem j d).mpr h)⟩

theorem evalUp (J : Initial i) {w E L B x t : U} {B' : V}
    (e : Matrix w E) (l : Matrix w L)
    (basic : ∀ j, j ∈ w → (row B' (i j) (i x) ↔ row B j x))
    (ev : Eval w B E L x t) : Eval (i w) B' (i E) (i L) (i x) (i t) := by
  refine ⟨J.subUp ev.1,?_⟩
  intro n hn
  obtain ⟨r,rw,eq⟩ := (J.down w n).mp hn
  subst n
  refine (J.mem r t).trans ((ev.2 r rw).trans (and_congr (not_congr ?_) (not_congr ?_)))
  · constructor
    · rintro ⟨j,k,m⟩
      exact ⟨i j,J.valUp k,(basic _ (matrixType l k).2).mpr m⟩
    · rintro ⟨j,k,m⟩
      obtain ⟨a,b,v,u,p⟩ := J.valDown l k
      have eq := J.one _ _ u
      subst a j
      exact ⟨b,v,(basic _ (matrixType l v).2).mp m⟩
  · constructor
    · rintro ⟨j,k,m⟩
      exact ⟨i j,J.valUp k,(J.mem j t).mpr m⟩
    · rintro ⟨j,k,m⟩
      obtain ⟨a,b,v,u,p⟩ := J.valDown e k
      have eq := J.one _ _ u
      subst a j
      exact ⟨b,v,(J.mem b t).mp m⟩

theorem readsAbs (J : Initial i) {w M : U} (m : Matrix w M) (t j : U) :
    Reads (i w) (i M) (i t) (i j) ↔ Reads w M t j := by
  constructor
  · rintro ⟨n,_,k,l⟩
    obtain ⟨a,b,v,u,p⟩ := J.valDown m k
    have eq := J.one _ _ u
    subst a n
    exact ⟨b,(matrixType m v).2,v,(J.mem b t).mp l⟩
  · rintro ⟨n,h,k,l⟩
    exact ⟨i n,(J.mem n w).mpr h,J.valUp k,(J.mem n t).mpr l⟩
end Initial

/-- A closed space of branches described by two countable relations.
The true basic neighborhoods meet each required level and no two of
them conflict. For a closed tree of cylinders these are length and
incompatibility. The dictionary is shared across the two universes. -/
def Admits (w levels clash : V) (P : V → Prop) :=
  (∀ n, n ∈ w → ∃ k, k ∈ w ∧ val levels n k ∧ P k) ∧
  ∀ j k, j ∈ w → k ∈ w → val clash j k → P j → P k → False

def Dictionary (w levels clash C c T : V) :=
  ∀ r, sub r w → (Admits w levels clash (el r) ↔
    ∃ y, row C c y ∧ ∀ k, k ∈ w → (row T k y ↔ k ∈ r))

theorem admitsDown {i : U → V} (J : Initial i) {w levels clash : U}
    (m : Matrix w levels) {P : U → Prop} {P' : V → Prop}
    (agree : ∀ k, k ∈ w → (P' (i k) ↔ P k))
    (valid : Admits (i w) (i levels) (i clash) P') : Admits w levels clash P := by
  constructor
  · intro n nw
    obtain ⟨k,_,v,p⟩ := valid.1 (i n) ((J.mem n w).mpr nw)
    obtain ⟨a,b,l,e,t⟩ := J.valDown m v
    have r := J.one _ _ e
    subst a k
    exact ⟨b,(matrixType m l).2,l,(agree b (matrixType m l).2).mp p⟩
  · exact fun j k u v l p q => valid.2 (i j) (i k) ((J.mem _ _).mpr u)
      ((J.mem _ _).mpr v) (J.valUp l) ((agree j u).mpr p) ((agree k v).mpr q)

theorem readSet (H : ZF V) (w M t : V) :
    ∃ r : V, sub r w ∧ ∀ k, k ∈ w → (k ∈ r ↔ Reads w M t k) := by
  obtain ⟨r,h⟩ := sep H w (Reads w M t)
    (ex (both (.mem 0 2) (both (valF 3 1 0) (.mem 0 4))))
    (push w (push M fun _ => t)) (by intro; simp only [Reads,exS,andS,valS,sat,push])
  exact ⟨r,fun k l => ((h k).mp l).1,fun k u => (h k).trans (and_iff_right u)⟩
end IU4101
