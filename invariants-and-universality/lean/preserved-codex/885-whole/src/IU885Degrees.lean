import IU885OneBit
/-! Descent to the very same register degrees used by the Martin cone quantifier. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P n m a b c d i j x y r X Y Z U V : M}


def DegreeMap (D d : M) := MapOn d (power ωₘ) D ∧
  ∀ x q, edge d x q ↔ Tape x ∧ DegreeOf x q

theorem degree_map {D : M} (h : Degrees D) : ∃ d, DegreeMap D d := by
  obtain ⟨d,j,k⟩ := graph_of (a:=power ωₘ) (b:=D) DegreeOf (by iu884_formula)
    (by
      intro x t
      obtain ⟨q,w⟩ := degree_exists x
      exact ⟨q,(h _).mpr ⟨x,power_spec.mp t,w⟩,w⟩)
    (fun _ _ _ _ e f => ZF.ext fun i => (e i).trans (f i).symm)
  exact ⟨d,j,fun x q => (k _ _).trans (and_congr_left fun _ => power_spec)⟩

theorem one_degree (k : n ∈ₘ ωₘ) (t : Apart X Y n) (u : DegreeOf X d) : DegreeOf Y d := by
  have w : Apart Y X n := fun i j e => (t i j e).symm
  intro Z
  exact (u Z).trans (and_congr_right fun _ => ⟨fun l =>
    ⟨oracle k w l.1,output_bit k w l.2⟩,fun l => ⟨oracle k t l.1,output_bit k t l.2⟩⟩)

theorem same_degree {D q : M} (h : DegreeMap D d) (e : edge d X q) (y : Tape Y)
    (l : EZero X Y) : edge d Y q := by
  let A := fun n => ∀ x y q, edge d x q → Tape y → Tail x y n → edge d y q
  have r : ∀ n, n ∈ₘ ωₘ → A n := by
    refine omega_induction A (by iu884_formula) ?_ ?_
    · intro x y q a b v
      have f := ((h.2 _ _).mp a).1
      have m : x = y := ZF.ext fun i =>
        ⟨fun j => (v _ (f _ j) (zero _)).mp j,fun j => (v _ (b _ j) (zero _)).mpr j⟩
      exact m ▸ a
    intro n k ih x y q a b v
    obtain ⟨z,o,i⟩ := splice b k x
    have t : Apart x z n := by
      intro j g m
      by_cases p : j ∈ₘ n
      · exact (i.inside p).symm
      exact (v _ g (fun e => ((mem_succ _ _).mp e).elim p m)).trans (i.outside p).symm
    exact ih z y q ((h.2 _ _).mpr ⟨o,one_degree k t ((h.2 _ _).mp a).2⟩)
      b (fun _ _ u => i.outside u)
  obtain ⟨n,k,t⟩ := l
  exact r _ k _ _ _ e y t

def Projects (p d H : M) := ∀ x q r, edge p x q → edge d x r → edge H q r

theorem project {D Q : M} (j : QuotientProjection Q p) (t : DegreeMap D d) :
    ∃ H, MapOn H Q D ∧ Projects p d H := by
  let A := fun q r => ∃ x, edge p x q ∧ edge d x r
  obtain ⟨H,h,w⟩ := graph_of (a:=Q) (b:=D) A (by iu884_formula)
    (by
      intro q k
      obtain ⟨x,e⟩ := (j.2.2 q k).1
      obtain ⟨r,v⟩ := t.1.2.1 _ (j.1.val e).1
      exact ⟨r,(t.1.val v).2,x,e,v⟩)
    (by
      rintro q k a b ⟨x,e,g⟩ ⟨y,v,u⟩
      have m := (((j.2.1 _ _).mp e).2 _).mp (((j.2.2 q k).2.1 _).mp v)
      exact t.1.2.2 _ _ _ (same_degree t g m.1 m.2) u)
  exact ⟨H,h,fun x _ _ e f => (w _ _).mpr ⟨(j.1.val e).2,x,e,f⟩⟩
