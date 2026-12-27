import IU631Single
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

namespace Alternating
variable {p q r s : Fn M} {u v : Γ → Fn M}


def moves (p q : Fn M) (n : N M) :=
  if hi (div2 n) = 0 then p (lo (div2 n)) else q (lo (div2 n))

theorem atEven (p q : Fn M) (n : N M) : moves p q (ev n) = p n := by
  simp only [moves,div_even,hi_cp,lo_cp,ite_true]
theorem atOdd (p q : Fn M) (n : N M) : moves p q (S (ev n)) = q n := by
  simp only [moves,div_odd,hi_cp,lo_cp,ite_eq_right nz]

theorem mergeV (h : FnV A u) (g : FnV A v) : FnV A (fun x => moves (u x) (v x)) := by
  have i := Num.norm (V.last A)
  have t := ((FnV.fixed (compDiv (fun _ : N M => 0)).1).call i)
  exact Num.cond (t.hi.eq (Num.const 0)) (h.up.call t.lo) (g.up.call t.lo)

theorem internalMoves (h : Inside p) (g : Inside q) : Inside (moves p q) :=
  (mergeV (A:=base M) (FnV.fixed h) (FnV.fixed g)).internal M.empty

def Payload (M : Model.{u}) (W z : M.obj) :=
  ∃ a b, z = graphOf (moves (val M a) (val M b)) ∧
    M.mem (M.ordered (graphOf (val M a)) (graphOf (val M b))) W

theorem payoff (W : M.obj) : ∃ V, ∀ z, M.mem z V ↔ Payload M W z := by
  have d : D (base M) (Payload M W) := by
    unfold Payload
    repeat' first | with_reducible apply FnV.graph | with_reducible apply mergeV
                  | with_reducible apply FnV.rd | word1
  obtain ⟨V,e⟩ := sep (M.power (M.power (M.power M.omega))) d
  refine ⟨V,fun z => (e z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨a,b,rfl,_⟩ := h
  exact graph_bound (internalMoves (fnVal M a) (fnVal M b)).graph

theorem wholePlay (h : Inside p) (g : Inside q) (W : M.obj) :
    Payload M W (graphOf (moves p q)) ↔ ∃ z, pairPlay p q z ∧ M.mem z W := by
  constructor
  · rintro ⟨a,b,e,k⟩
    have r := (internalMoves h g).graph.fun_eq.symm.trans
      (show val M (graphOf (moves p q)) = moves (val M a) (val M b)
        by rw [e,(internalMoves (fnVal M a) (fnVal M b)).graph.fun_eq])
    have hp : p = val M a := by
      funext n
      rw [← atEven p q n,r,atEven]
    have hq : q = val M b := by
      funext n
      rw [← atOdd p q n,r,atOdd]
    rw [← hp,← hq] at k
    exact ⟨_,⟨_,_,h.graph,g.graph,rfl⟩,k⟩
  · rintro ⟨z,⟨a,b,ea,eb,rfl⟩,k⟩
    exact ⟨a,b,by rw [ea.fun_eq,eb.fun_eq],by
      rw [ea.fun_eq,eb.fun_eq,h.graph.eq ea,g.graph.eq eb]
      exact k⟩

def Header (p q : Fn M) (n : N M) (a : M.obj) :=
  ∀ z, M.mem z a ↔ ∃ j : N M, j < n ∧ z = M.ordered j.v (moves p q j).v

theorem headerD (h : FnV A u) (g : FnV A v) (l : Num A i) (b : V A a) :
    D A (fun t => Header (u t) (v t) (i t) (a t)) := by
  unfold Header
  apply D.all
  apply D.iff ((V.last _).mem b.up)
  apply D.exN
  have j := Num.norm (V.last A.up)
  exact (j.lt l.up.up).and ((V.last A).up.eq
    (j.v.ord (((mergeV h g).up.up.call j).v)))

theorem headerIn (h : Inside p) (g : Inside q) (n : N M) : ∃ a, Header p q n a := by
  let B := fun z => ∃ j : N M, j < n ∧ z = M.ordered j.v (moves p q j).v
  have d : D (base M) B := by
    unfold B
    apply D.exN
    have j := Num.norm (V.last (base M))
    exact (j.lt (Num.const _)).and ((V.root M).up.eq
      (j.v.ord (((FnV.fixed (internalMoves h g)).call j).v)))
  obtain ⟨a,f⟩ := sep (graphOf (moves p q)) d
  refine ⟨a,fun z => (f z).trans ⟨And.right,fun t => ⟨?_,t⟩⟩⟩
  obtain ⟨j,_,e⟩ := t
  exact ((internalMoves h g).graph z).mpr ⟨j,e⟩

end Alternating
end IU631FO
