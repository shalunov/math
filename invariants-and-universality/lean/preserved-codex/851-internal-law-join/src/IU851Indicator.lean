import IU851CompareLaws
import IU851Strategies
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

theorem complete845 {Y W : M.obj} (ad : AD M) (h : Ultra M Y W) :
    IU845.Complete M.omega Y W := by
  intro s g b t
  obtain ⟨A,l,d⟩ := countably_complete ad h s ((seq_map W s).mp g)
  have e : A = b := by
    apply M.ext
    intro y
    rw [d,←mem845 y b,t]
    constructor
    · intro a
      refine ⟨(M.power_spec Y _).mp (h.typed A l) y ((d y).mpr a),?_⟩
      intro i X u
      have z := typed g u
      exact z.2.2 ▸ a ⟨i,z.1⟩
    · exact fun a i => a.2 _ _ (at_read g i.ok)
  exact e ▸ l

theorem empty_cut (M : Model.{u}) : IU845.UnitCut M.omega M.empty := by
  refine ⟨fun p h => (M.empty_spec p h).elim,fun p _ => ?_⟩
  exact iff_of_false (M.empty_spec p) fun ⟨q,h,_⟩ => M.empty_spec q h

/-- The same indicator probability, in the provider's antitone-sequence
form. The full cut is a unit value whenever a fair-law graph is given. -/
theorem probability845 {Y W : M.obj} (ad : AD M) (h : Ultra M Y W)
    (one : IU845.UnitCut M.omega (full M)) :
    IU845.Probability M.omega (full M) Y (recode M (kappa M Y W)) (fun A => IU845.Sub A Y) := by
  have i := lift_indicator Y W
  have eval {A v : M.obj} (a : IU845.At (recode M (kappa M Y W)) A v) :
      M.sub A Y ∧ v = swap M (ind M W A) :=
    (table_iff (recoded_entries (indicator_spec Y W)) _ _).mp ((edge845 _ _ _).mp a)
  have fixed {A v : M.obj} (a : IU845.At (recode M (kappa M Y W)) A v)
      (n : ¬ M.mem A W) : v = M.empty := by
    simpa only [ind,ite_eq_right n,swap_zero] using (eval a).2
  refine ⟨⟨⟨?_,i.1.2⟩,?_,?_,?_⟩,(i.2 Y (fun _ u => u) _).mpr (.inl ⟨h.top,rfl⟩)⟩
  · intro t a
    obtain ⟨x,v,p,b,u⟩ := i.1.1 t a
    refine ⟨x,v,p,?_,u⟩
    rcases b with rfl|rfl
    · exact empty_cut M
    · exact one
  · intro A v e a
    have z := M.ext A M.empty fun x => iff_of_false (e x) (M.empty_spec x)
    rw [fixed a (fun l => h.bottom (z ▸ l))]
    exact M.empty_spec
  · intro A B T a b t d u e f g
    have z : T = cup M A B := M.ext _ _ fun x => (u x).trans (mem_cup _ _ _).symm
    have y : M.mem T W ↔ M.mem A W ∨ M.mem B W := z ▸ cup_large h (eval e).1 (eval f).1
    by_cases l : M.mem A W
    · have k : ¬ M.mem B W := fun p => by
        obtain ⟨x,aa,bb⟩ := choices h l p
        exact d x aa bb
      rw [fixed f k]
      refine .inr (.inl ⟨M.empty_spec,?_⟩)
      rw [(eval e).2,(eval g).2]
      simp only [ind,ite_eq_left l,ite_eq_left (y.mpr (.inl l))]
    · rw [fixed e l]
      refine .inl ⟨M.empty_spec,?_⟩
      rw [(eval f).2,(eval g).2]
      simp only [ind,y,l,false_or]
  intro s g _ v p _ _
  have z : ∃ n : N M, ¬ M.mem (read M s n.v) W := by
    by_contra! k
    obtain ⟨A,l,d⟩ := countably_complete ad h s ⟨(exact_graph.mp g).1,k⟩
    obtain ⟨x,a,_⟩ := choices h l h.top
    obtain ⟨j,B,b,n⟩ := v x
    have u := typed g b
    exact n (u.2.2 ▸ (d x).mp a ⟨j,u.1⟩)
  obtain ⟨n,k⟩ := z
  have t := at_read g n.ok
  exact ⟨_,_,_,t,(i.2 _ (typed g t).2.1 _).mpr (.inr ⟨k,rfl⟩),M.empty_spec p⟩

theorem scope845 {q Y : M.obj} (ad : AD M) (s : Surjection M Y q)
    (c : CountableFibres M Y q) {coin : M.obj}
    (f : IU845.Fair M.omega (C M) (full M) coin) :
    IU845.Scope M.omega (C M) coin M.empty (full M) Y q :=
  ⟨sameOmega M,ad845 ad,M.power_spec M.omega,M.empty_spec,one845 M,f,quotient s c⟩

theorem symmetry {coin : M.obj} (f : IU845.Fair M.omega (C M) (full M) coin)
    (n : N M) (s t A B : M.obj) (hs : M.sub s n.v) (ht : M.sub t n.v)
    (a : Cylinder M n s A) (b : Cylinder M n t B) :
    read M (recode M coin) A = read M (recode M coin) B := by
  obtain ⟨_,_,_,_,v,_,_,_,_,_,_,u⟩ := f.2 _ n.ok
  have d := (exact_graph.mp f.1.1.1).1
  have val' (r X : M.obj) (hr : M.sub r n.v) (h : Cylinder M n r X) :
      read M (recode M coin) X = swap M v := by
    have rc := (M.power_spec M.omega r).mpr (fun x hx => subomega n x (hr x hx))
    have e := typed f.1.1.1 (u r X rc ((cylinder n r X).mpr h))
    exact graph_read (recoded_entries d) e.1 (congrArg _ e.2.2)
  exact (val' s A hs a).trans (val' t B ht b).symm

end IU851.Join
