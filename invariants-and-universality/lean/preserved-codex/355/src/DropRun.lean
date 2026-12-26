import DropOpen

open Set Filter Topology Function InvariantsUniversality.GregoryFragment
open scoped Classical
namespace IU355
open Key
variable {U : ℕ → Set X} {B : ActualThreeColumnBank U}

structure Run (B : ActualThreeColumnBank U) where
  p : ℕ → X → Word
  lc : ∀ n, Local (p n)
  ready : ∀ n x, Ready n x (p n x)
  step : ∀ n x, Move n x (p n x) (p (n+1) x)
  hit : ∀ n x, Hit B x n (p (n+1) x)

theorem run_exists (B : ActualThreeColumnBank U) (o : ∀ n, IsOpen (U n)) :
    Nonempty (Run B) := by
  let S (n : ℕ) := {p : X → Word // Local p ∧ ∀ x, Ready n x (p x)}
  have next (n : ℕ) (p : S n) : ∃ q : S (n+1),
      ∀ x, Move n x (p.val x) (q.val x) ∧ Hit B x n (q.val x) := by
    obtain ⟨q,hq,s⟩ := select (fun x q => Move n x (p.val x) q ∧ Hit B x n q) (by
      intro x
      obtain ⟨w,m⟩ := advance (p.property.2 x)
      obtain ⟨r,e,g,h⟩ := enter B m.ready.toGood
      refine ⟨r,?_⟩
      filter_upwards [p.property.1 x,(m.ext e g).near,hit_near B (o n) h] with y he a b
      rw [he]
      exact ⟨a,b⟩)
    exact ⟨⟨q,hq,fun x => (s x).1.ready⟩,s⟩
  choose f hf using next
  let start : S 0 := ⟨fun _ => [], fun _ => Eventually.of_forall (fun _ => rfl),
    fun _ => ⟨⟨by simp,by simp⟩,by simp⟩⟩
  let p : ∀ n, S n := Nat.rec start f
  exact ⟨⟨fun n => (p n).val, fun n => (p n).property.1, fun n => (p n).property.2,
    fun n x => (hf n (p n) x).1,fun n x => (hf n (p n) x).2⟩⟩

namespace Run
variable (r : Run B)

theorem chain (x : X) {n m : ℕ} (h : n ≤ m) : r.p n x <+: r.p m x := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step m _ ih => exact ih.trans ((List.prefix_append _ _).trans (r.step m x).pair)

theorem long (n : ℕ) (x : X) : n ≤ (r.p n x).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have a := (r.step n x).pair.length_le
    simp only [List.length_append,marks,List.length_cons,List.length_nil] at a
    omega

def output (x : X) (i : ℕ) : C := val B x ((r.p (i+1) x)[i]'(r.long (i+1) x))

theorem reads (x : X) (n : ℕ) : Reads B x (r.p n x) (r.output x) := by
  intro i hi
  unfold output
  apply congrArg (val B x)
  rcases le_total (i+1) n with a | a
  · exact (r.chain x a).getElem (r.long _ _)
  · exact ((r.chain x a).getElem hi).symm

theorem cont : Continuous r.output := by
  refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun x => ?_
  let a := (r.p (i+1) x)[i]'(r.long (i+1) x)
  apply (val_cont B a).continuousAt.congr_of_eventuallyEq
  filter_upwards [r.lc (i+1) x] with y hy
  unfold output
  exact congrArg (val B y) (by simp only [a,hy])

theorem appears {x : X} {n : ℕ} {a : Key} (h : a ∈ r.p n x) :
    val B x a ∈ range (r.output x) := by
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
  exact ⟨i,(r.reads x n i hi).trans (congrArg _ e)⟩

theorem first_marker (n : ℕ) (x : X) :
    r.output x (r.p n x).length = val B x (mark n (bit x n)) := by
  have e := (r.step n x).pair
  have h : (r.p n x).length < (r.p n x ++ marks n x).length := by simp [marks]
  rw [r.reads x (n+1) _ (h.trans_le e.length_le),← e.getElem h]
  simp [marks]

theorem recover {x y : X} (eq : r.output x = r.output y) (n : ℕ)
    (le : (r.p n x).length ≤ (r.p n y).length) : bit x n = bit y n := by
  rcases le.eq_or_lt with e | lt
  · have t := r.first_marker n x
    rw [eq,e,r.first_marker] at t
    rcases same_kind (B.independent t) with a | ⟨_,_,_,a,_⟩
    · exact (Key.mark.inj a).2.symm
    · contradiction
  · have t := r.first_marker n x
    rw [eq,r.reads y n _ lt] at t
    rcases same_kind (B.independent t) with a | ⟨_,_,_,_,a,_⟩
    · have k := (r.ready n y).ok _ (List.getElem_mem lt)
      rw [a] at k
      exact absurd k (lt_irrefl n)
    · contradiction

theorem inj : Injective r.output := by
  intro x y eq
  funext i j
  let n := Nat.pair i j
  have e : bit x n = bit y n := (le_total (r.p n x).length (r.p n y).length).elim
    (r.recover eq n) (fun h => (r.recover eq.symm n h).symm)
  simpa [n,bit] using e

end Run
end IU355
