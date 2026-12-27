import FixedStrategy824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def rows2 (P Q : Wire M) : Wire M :=
  fun i j => taggedRow h (zero h) P i j ∨ taggedRow h (one h) Q i j
def edges2 (P Q : Wire M) : Wire M :=
  fun i j => liftEdge h (zero h) (zero h) P i j ∨ liftEdge h (one h) (one h) Q i j

def combine (L R : Lists M) : Lists M where
  X := rows2 h L.X R.X
  Y := rows2 h L.Y R.Y
  pos := edges2 h L.pos R.pos
  neg := edges2 h L.neg R.neg
  out := Eq

variable {L R : Lists M}
theorem stored2 (l : stored L) (r : stored R) : stored (combine h L R) := by
  have a : ∀ {P Q : Wire M}, RelIn M P → RelIn M Q → RelIn M (rows2 h P Q) :=
    fun p q => Indexed.union h (tag h _ p) (tag h _ q)
  have b : ∀ {P Q : Wire M}, RelIn M P → RelIn M Q → RelIn M (edges2 h P Q) :=
    fun p q => Indexed.union h (tagged h _ _ p) (tagged h _ _ q)
  exact ⟨a l.1 r.1,a l.2.1 r.2.1,b l.2.2.1 r.2.2.1,b l.2.2.2.1 r.2.2.2.1,diag h⟩

def branch (L R : Lists M) (a : O M) (B : Lists M) :=
  (a = zero h ∧ B = L) ∨ (a = one h ∧ B = R)

variable {a : O M} {B : Lists M}
theorem component (b : branch h L R a B) (i k : O M) :
    ((combine h L R).X (pair h a i) k ↔ B.X i k) ∧
    ((combine h L R).Y (pair h a i) k ↔ B.Y i k) ∧
    ((combine h L R).pos (pair h a i) k ↔ ∃ j, k = pair h a j ∧ B.pos i j) ∧
    ((combine h L R).neg (pair h a i) k ↔ ∃ j, k = pair h a j ∧ B.neg i j) := by
  have e := (numbers h).1
  obtain ⟨c,j,rfl⟩ := decompose h k
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [combine,rows2,edges2,taggedRow_iff,lift_iff,e,Ne.symm e,pair_eq,
      true_and,false_and,false_or,or_false] <;> grind

theorem valid2 (l : valid L) (r : valid R) : valid (combine h L R) := by
  refine ⟨?_,fun i => ⟨i,rfl,fun _ e => Eq.symm e⟩⟩
  intro S s ne
  obtain ⟨x,g⟩ := h.inhabited_of_ne ne
  obtain ⟨c,k,e⟩ := decompose h ⟨x,s _ g⟩
  have z : Holds M S (pair h c k) := e ▸ (show Holds M S ⟨x,s _ g⟩ from g)
  by_cases t : ∃ T, branch h L R c T
  · obtain ⟨T,b⟩ := t
    have vt : valid T := by rcases b with ⟨_,rfl⟩|⟨_,rfl⟩; exact l; exact r
    obtain ⟨U,m,q⟩ := sectionIn h c S
    obtain ⟨i,v,w⟩ := vt.1 U m (h.ne_empty ((q _).mpr z))
    refine ⟨_,(q _).mp v,?_⟩
    intro j sj d
    have u := (component h b i j).2.2
    rcases d with d|d
    · obtain ⟨t,rfl,a⟩ := u.1.mp d
      exact w _ ((q _).mpr sj) (.inl a)
    · obtain ⟨t,rfl,a⟩ := u.2.mp d
      exact w _ ((q _).mpr sj) (.inr a)
  · refine ⟨_,z,?_⟩
    intro j _ d
    obtain ⟨a,i,rfl⟩ := decompose h j
    simp only [deps,combine,edges2,lift_iff] at d
    rcases d with (⟨v,_⟩|⟨v,_⟩)|(⟨v,_⟩|⟨v,_⟩)
    · exact t ⟨_,.inl ⟨v,rfl⟩⟩
    · exact t ⟨_,.inr ⟨v,rfl⟩⟩
    · exact t ⟨_,.inl ⟨v,rfl⟩⟩
    · exact t ⟨_,.inr ⟨v,rfl⟩⟩
end Brief824.Game
