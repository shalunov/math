import BitTables1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace BorelHosts
open IU1634.Native.Palette (pair_of)
open Syntax.LMSW (Square Algebra ClosedSet agrees)
variable {U W F L M H : V.obj}

open IU16410 (Sets)

def Rectangles (N : Sets.{0}) (K Z C : N.obj) :=
  N.sub C (N.power Z) ∧
  (∀ U W, N.sub U K → N.sub W K → ∃ A, N.mem A C ∧ ∀ x y, N.mem x K → N.mem y K →
    (N.atPair A x y ↔ N.mem x U ∧ N.mem y W)) ∧
  (∀ A, N.mem A C → ∃ B, N.mem B C ∧ ∀ t, N.mem t Z → (N.mem t B ↔ ¬N.mem t A)) ∧
  ∀ S, N.Map S N.omega C → ∃ A, N.mem A C ∧ ∀ t, N.mem t Z →
    (N.mem t A ↔ ∃ i, N.mem i N.omega ∧ N.mem t (N.app S i))

def Kunen (N : Sets.{0}) (K : N.obj) :=
  ∀ Z C, Syntax.LMSW.Product N Z K K → Rectangles N K Z C →
    ∀ R, N.sub R Z → N.mem R C

theorem coordinate (b : V.Product K K Z) (c : Rectangles V.toSets K Z C)
    (d : Bool) (L : V.obj) : Reads V Z C (fun t => V.ev L (field V d t)) := by
  intro i _
  obtain ⟨Y,h⟩ := V.defineSet K (fun x => V.mem i (V.ev L x)) (by cells1634)
  have sub : V.sub Y K := fun _ h' => ((h _).mp h').1
  have s : V.sub K K := fun _ u => u
  cases d
  · obtain ⟨A,u,v⟩ := c.2.1 _ _ sub s
    refine ⟨A,u,?_⟩
    intro t ht
    obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp ht
    change V.atPair A x y ↔ V.mem i (V.ev L (π₀ V (V.ordered x y)))
    rw [v _ _ hx hy,h,π₀_pair,and_iff_left hy,and_iff_right hx]
  obtain ⟨A,u,v⟩ := c.2.1 _ _ s sub
  refine ⟨A,u,?_⟩
  intro t ht
  obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp ht
  change V.atPair A x y ↔ V.mem i (V.ev L (π₁ V (V.ordered x y)))
  rw [v _ _ hx hy,h,π₁_pair,and_iff_right hx,and_iff_right hy]

theorem kunen (h : Syntax.LMSW.Sigma V.toSets (Cantor V) W D) (f : Factors V D i)
    (hi : V.mem i V.omega) (a : V.AtMost K (Cantor V)) : Kunen V.toSets K := by
  intro Z C b c R r
  obtain ⟨L,M,l,m,v⟩ := f _ a R
  have s : V.sub K K := fun _ u => u
  obtain ⟨A,x,_⟩ := c.2.1 _ _ s s
  have w : Family V Z C := ⟨c.1,⟨A,x⟩,c.2.2.1,c.2.2.2⟩
  obtain ⟨B,y,k⟩ := w.bit (g₀:=fun t => V.ev L (π₀ V t)) (g₁:=fun t => V.ev M (π₁ V t))
    (fun t => (DF.const _ L).ev (fieldDF V false t))
    (fun t => (DF.const _ M).ev (fieldDF V true t))
    (coordinate b c false L) (coordinate b c true M)
    (by intro z hz;obtain ⟨i,j,u,_,rfl⟩ := (b _).mp hz;simp only [π₀_pair];exact ev_mem l u)
    (by intro z hz;obtain ⟨i,j,_,u,rfl⟩ := (b _).mp hz;simp only [π₁_pair];exact ev_mem m u) h hi
  have eq : B = R := by
    apply V.laws.ext
    intro t
    by_cases ht : V.mem t Z
    · obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp ht
      have z := k _ ht
      simp only [π₀_pair,π₁_pair,ev_map l hx,ev_map m hy] at z
      exact z.trans (v _ _ hx hy).symm
    exact iff_of_false (fun g => ht ((V.laws.power_spec _ _).mp (c.1 _ y) _ g)) (fun g => ht (r _ g))
  exact eq ▸ y

end BorelHosts
end IU1636.Relative
