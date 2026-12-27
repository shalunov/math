import IU1077StraightLinks
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

/-- A record of all possible last directions of a shortest path.
The function outside the indicated set is filled with the root. -/
inductive Stack
  | root
  | layer (parents : Set Ray) (fetch : Ray → Stack)

open Stack
variable {s q : Stack} {d e t r u : Ray} {n : ℕ}

def Down : Stack → Ray → Prop
  | root,_ => False
  | layer P _,d => d ∈ P
def prev : Stack → Ray → Stack
  | root,_ => root
  | layer _ f,d => f d

def Near (s : Stack) (d : Ray) := ∃ r, Down s r ∧ Adj r d
def Flat (s : Stack) (d : Ray) := ¬Down s d ∧ Near s d
def Up (s : Stack) (d : Ray) := ¬Down s d ∧ ¬Near s d
def Clique (s : Stack) := ∀ ⦃d e⦄, Down s d → Down s e → d = e ∨ Adj d e

theorem Up.not_down (h : Up s d) (a : Adj d e) : ¬Down s e :=
  fun k => h.2 ⟨_,k,a.symm⟩

theorem Up.neighbor (h : Up s d) (a : Adj d e) : Flat s e ∨ Up s e :=
  or_iff_not_imp_left.mpr fun hn => ⟨h.not_down a,fun n => hn ⟨h.not_down a,n⟩⟩

theorem common (c : Clique s) (hd : Down s d) (he : Down s e)
    (a : Adj d r) (b : Adj e r) : d = e := by
  rcases c hd he with h|h
  · exact h
  exact (tri h b a.symm).elim

theorem sole (c : Clique s) (h : Up s d) (a : Adj d e) (b : Adj d r)
    (he : Flat s e) (hr : Flat s r) : e = r := by
  obtain ⟨p,hp,ap⟩ := he.2
  obtain ⟨q,hq,aq⟩ := hr.2
  rcases c hp hq with h'|h'
  · subst q
    exact quad a ap.symm aq b.symm (by rintro rfl; exact h.1 hp)
  exact (pent a ap.symm h' aq b.symm).elim

theorem beyond (c : Clique s) (hd : Down s d) (a : Adj d e) (b : Adj e t)
    (hne : d ≠ t) (he : ¬Down s e) : Up s t := by
  constructor
  · intro ht
    exact hne (common c hd ht a b.symm)
  rintro ⟨r,hr,ar⟩
  rcases c hd hr with h|h
  · subst r; exact tri a b ar.symm
  exact he ((quad a b ar.symm h.symm hne).symm ▸ hr)

def levelWith (s : Stack) (recStep : Ray → Ray → Stack) (d : Ray) :=
  if h : Near s d then recStep h.choose (side h.choose d) else root

def extra (s : Stack) (d t : Ray) := Adj (J d) t ∧ Flat s (side (J d) t)

def extend (s : Stack) (level : Ray → Stack) (d : Ray) : Stack :=
  layer {t | t = J d ∨ extra s d t}
    (fun t => if t = J d then s else if extra s d t then level (side (J d) t) else root)

/-- Level moves are calculated one layer lower. -/
def grow : Stack → Ray → Stack
  | root => extend root (fun _ => root)
  | layer P f => extend (layer P f) (levelWith (layer P f) (fun r => grow (f r)))

def level (s : Stack) := levelWith s (fun r => grow (prev s r))

theorem grow_eq (s d) : grow s d = extend s (level s) d := by
  cases s with
  | root =>
    have h : level root = fun _ => root := by
      funext t
      simp [level,levelWith,Near,Down]
    rw [h,grow]
  | layer => rfl

theorem level_eq (c : Clique s) (hd : Down s d) (a : Adj d e) :
    level s e = grow (prev s d) (side d e) := by
  have h : Near s e := ⟨_,hd,a⟩
  have hm := common c hd h.choose_spec.1 a h.choose_spec.2
  unfold level levelWith
  rw [dite_eq_left h,← hm]

theorem parents (s d t) : Down (grow s d) t ↔ t = J d ∨ extra s d t := by
  rw [grow_eq]; rfl

theorem primary (s d) : Down (grow s d) (J d) := (parents ..).mpr (.inl rfl)
@[simp] theorem fetch (s d) : prev (grow s d) (J d) = s := by
  rw [grow_eq]; simp [extend,prev]

theorem secondary (s : Stack) (a : Adj d e) :
    Down (grow s d) (side d e) ↔ Flat s e := by
  rw [parents,extra,a.reflect]
  simp [a.child,a.child.ne.symm]

theorem fetch_second (a : Adj d e) (h : Flat s e) :
    prev (grow s d) (side d e) = level s e := by
  rw [grow_eq]; simp [extend,prev,extra,a.child,a.child.ne.symm,a.reflect,h]

end Straight

end
end IU1077.Cap.Development
