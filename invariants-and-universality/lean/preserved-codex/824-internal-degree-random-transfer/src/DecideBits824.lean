import RealNames824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def condition (M : Sets.{u}) (p : M.obj) := code M p ∧ positive M (event M p)
def strengthens (M : Sets.{u}) (p q : M.obj) :=
  condition M p ∧ aeLe M (event M p) (event M q)
/-- The non-null members of the pair form a maximal antichain.
The density assertion exhibits a common positive refinement. -/
def maximalPair (M : Sets.{u}) (p q : M.obj) :=
  code M p ∧ code M q ∧
  (∀ s, strengthens M s p → ¬strengthens M s q) ∧
  ∀ r, condition M r → ∃ s, strengthens M s r ∧ (strengthens M s p ∨ strengthens M s q)

variable {C Q V T p q : M.obj}
include h
theorem refines {r : M.obj} (a : code M r) (b : code M p)
    (e : positive M (fun x => event M r x ∧ event M p x)) :
    ∃ s, strengthens M s r ∧ strengthens M s p := by
  obtain ⟨s,c,u⟩ := event_and h a b
  have w : condition M s := ⟨c,fun z => e (null_sub z fun _ rx => (u _ rx).mpr)⟩
  exact ⟨s,⟨w,ae_of h fun _ rx m => ((u _ rx).mp m).1⟩,
    w,ae_of h fun _ rx m => ((u _ rx).mp m).2⟩

theorem decision (z : choice M) (a : code M p) (b : code M q)
    (e : ∀ x, real M x → (event M q x ↔ ¬event M p x)) : maximalPair M p q := by
  refine ⟨a,b,?_,?_⟩
  · intro s u v
    apply u.1.2
    refine null_sub (null_union h z u.2 v.2) ?_
    intro x rx t
    by_cases k : event M p x
    · exact .inr ⟨t,fun l => (e _ rx).mp l k⟩
    · exact .inl ⟨t,k⟩
  · intro r g
    rcases positive_split h z g.2 (event M p) with t|t
    · obtain ⟨s,f,m⟩ := refines h g.1 a t
      exact ⟨s,f,.inl m⟩
    · have u : positive M (fun x => event M r x ∧ event M q x) :=
        fun m => t (null_sub m fun _ rx v => ⟨v.1,(e _ rx).mpr v.2⟩)
      obtain ⟨s,f,m⟩ := refines h g.1 b u
      exact ⟨s,f,.inr m⟩

def decides (M : Sets.{u}) (V T A B f : M.obj) :=
  ∀ i, nat M i →
    M.app V (M.app A i) = M.app T i ∧ maximalPair M (M.app A i) (M.app B i) ∧
    (∀ x, real M x → (event M (M.app A i) x ↔ digit M f i x) ∧
      (event M (M.app B i) x ↔ ¬digit M f i x)) ∧
    ∀ s, condition M s →
      (belowClass M (M.app V s) (M.app T i) ↔ aeLe M (event M s) (digit M f i)) ∧
      (belowClass M (M.app V s) (M.app V (M.app B i)) ↔ aeLe M (event M s) (fun x => ¬digit M f i x))

theorem bit_names (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (m : M.Map T M.omega Q) :
    ∃ A B p f, events M A ∧ events M B ∧ code M p ∧ reads_bits M A p ∧
      represented M p f ∧ Word.allBasic h f ∧ namesReal M Q T f ∧ decides M V T A B f := by
  obtain ⟨A,r,f,a,l,c,g,u,y,w,e⟩ := read_name h z d t m
  obtain ⟨s,b,n⟩ := export_code h (complement h (event_family h a))
  obtain ⟨B,v,k⟩ := separate_outputs h d b
  refine ⟨A,B,r,f,a,v,c,g,u,y,w,?_⟩
  intro i ni
  have p' (x) (rx : real M x) : event M (M.app B i) x ↔ ¬event M (M.app A i) x :=
    (k _ ni x rx).trans (n ⟨M,same h,x,x,rx,rx⟩ ⟨i,ni⟩)
  have q' (x) (rx : real M x) : event M (M.app B i) x ↔ ¬digit M f i x :=
    (p' x rx).trans (not_congr (e x i rx ni).symm)
  refine ⟨l i ni,decision h z (a.2 i ni) (v.2 i ni) p',
    fun _ rx => ⟨(e _ _ rx ni).symm,q' _ rx⟩,?_⟩
  intro j r'
  rw [← l i ni,quotient_le h z t r'.1 (a.2 i ni),quotient_le h z t r'.1 (v.2 i ni)]
  have eq := ae_of_iff h (P := digit M f i) (Q := event M (M.app A i)) fun _ rx => e _ _ rx ni
  have eq' := ae_of_iff h q'
  exact ⟨⟨fun j => ae_trans h z j eq.2,fun j => ae_trans h z j eq.1⟩,
    ⟨fun j => ae_trans h z j eq'.1,fun j => ae_trans h z j eq'.2⟩⟩
end Brief824.Degree
