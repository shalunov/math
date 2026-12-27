import CanonicalOrder824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {A E G r b x : M.obj}
include h

/-- Take a minimal node whose rank exceeds b. The union in the rank
equation must witness b as the actual rank of a predecessor. -/
theorem range_down (w : Rank.wf M A E) (g : Rank.closed M A E G)
    (u : M.mem x A) (e : M.atPair G x r) (v : M.mem b r) :
    ∃ y, M.mem y A ∧ M.atPair G y b := by
  obtain ⟨S,t⟩ := h.separation (someQ (both (cell 2 1 0) (.mem 3 0))) (push G fun _ => b) A
  have q : ∀ y, M.mem y S ↔ M.mem y A ∧ ∃ s, M.atPair G y s ∧ M.mem b s := by
    intro y
    rw [t]
    simp only [some_ok,both_ok,cell_ok _ h,mem_ok,push]
  obtain ⟨y,k,n⟩ := w S (fun i m => ((q i).mp m).1) (h.ne_empty ((q x).mpr ⟨u,r,e,v⟩))
  obtain ⟨_,s,d,c⟩ := (q y).mp k
  obtain ⟨z,a,⟨l,m⟩,o,rfl|j⟩ := ((g y s d).2 b).mp c
  · exact ⟨z,l,o⟩
  · exact False.elim (n z ((q z).mpr ⟨l,a,o,j⟩) m)

theorem order_type (d : wellOrder M A E) : ∃ R, M.Ordinal R ∧ M.Equinum A R := by
  obtain ⟨G,g,t,u⟩ := Rank.ranks_exist h d.1
  obtain ⟨R,r⟩ := h.separation (someQ (both (.mem 0 2) (cell 3 0 1)))
    (push A fun _ => G) (M.sUnion (M.sUnion G))
  have q : ∀ i, M.mem i R ↔ ∃ x, M.mem x A ∧ M.atPair G x i := by
    intro i
    rw [r]
    simp only [some_ok,both_ok,cell_ok _ h,mem_ok,push]
    exact ⟨And.right,fun z => ⟨z.elim fun _ e => h.bound e.2,z⟩⟩
  have o : ∀ i, M.mem i R → M.Ordinal i := by
    intro i m
    obtain ⟨x,v,e⟩ := (q _).mp m
    exact Rank.ordinal_values h d.1 g x v i e
  refine ⟨R,⟨?_,fun i m => (o i m).1,fun i j a b => h.compare (o i a) (o j b)⟩,?_⟩
  · intro i m b v
    obtain ⟨x,l,e⟩ := (q i).mp m
    exact (q b).mpr (range_down h d.1 g l e v)
  obtain ⟨f,m,e⟩ := h.tabulate (D := A) (Y := R) (M.atPair G) (cell 3 2 0) (fun _ => G)
    (by intro x _ y z; rw [cell_ok _ h]; rfl) (by
      intro x k
      obtain ⟨i,l⟩ := t x k
      exact ⟨i,(q i).mpr ⟨x,k,l⟩,l,fun j v => u x j i v l⟩)
  have strict : ∀ x y, M.mem x A → M.mem y A → M.atPair E x y → M.mem (M.app f y) (M.app f x) :=
    fun x y hx hy v => ((g x _ (e x hx)).2 _).mpr ⟨y,_,⟨hy,v⟩,e y hy,.inl rfl⟩
  refine ⟨f,m,?_,?_⟩
  · intro x y a b v
    rcases d.2.1 x y a b with z|z|z
    · exact z
    · have w := strict _ _ a b z
      rw [v] at w
      exact False.elim (h.no_loop _ w)
    · have w := strict _ _ b a z
      rw [v] at w
      exact False.elim (h.no_loop _ w)
  · intro i k
    obtain ⟨x,a,b⟩ := (q i).mp k
    exact ⟨x,a,u x _ _ (e x a) b⟩

def choice (M : Sets.{u}) := ∀ A, ∃ R, M.Ordinal R ∧ M.Equinum A R
def pureZFC (M : Sets.{u}) := ZF M ∧ choice M

theorem relative_choice {p : M.obj} (rp : real M p) : choice (model h p) := by
  intro A
  obtain ⟨_,w,_⟩ := well_order (inner_zf h p) (A := A) (fun x _ => reconstruct h rp x)
  exact order_type (inner_zf h p) w
end Brief824.Relative
