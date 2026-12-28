import FragElementary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open IU11121.Hull

def Full (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ x, V.mem x A → Count V x → V.sub x A

theorem full (V : ZFCModel.{0}) (H : V.obj) (tr : V.isTrans H) : Enough V H (Full V) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨f,r⟩ := V.relate T H (V.env V.omega)
    (fun s => ∃ x y, s 0 = V.ordered x y ∧ V.AtMost x (s 2) ∧ V.mem (s 1) x)
    (by
      apply D.some
      apply D.some
      exact (D.orderedEq V 2 1 0).both ((D.atMost V 1 7).both (D.atom V 3 1)))
  change V.Rel T H f (fun i z => ∃ x y, i = V.ordered x y ∧ Count V x ∧ V.mem z x) at r
  refine ⟨f,?_,?_⟩
  · intro x y hx hy B b
    have e : ∀ z, V.mem z B → Count V x ∧ V.mem z x := by
      intro z hz
      obtain ⟨u,v⟩ := (b _).mp hz
      obtain ⟨i,j,a,w,d⟩ := (r.2 _ _ ((t _).mpr ⟨_,_,hx,hy,rfl⟩) u).mp v
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a
      exact ⟨w,d⟩
    by_cases m : ∃ z, V.mem z B
    · obtain ⟨z,hz⟩ := m
      exact ZFCModel.trans (sub_bound (fun _ n => (e _ n).2)) (e z hz).1
    exact sub_bound (fun _ n => (m ⟨_,n⟩).elim)
  intro A s c x hx d z hz
  have a := s x hx
  have u := tr _ a _ hz
  exact c.2 _ _ _ hx hx u ((r.2 _ _ ((t _).mpr ⟨_,_,a,a,rfl⟩) u).mpr ⟨_,_,rfl,d,hz⟩)

def dataSet (V : ZFCModel.{0}) (S : V.obj) : List V.obj → V.obj
  | [] => V.adjoin S V.omega
  | a :: l => V.adjoin (dataSet V S l) a

theorem data_iff (l : List V.obj) :
    V.mem x (dataSet V S l) ↔ V.mem x S ∨ x = V.omega ∨ x ∈ l := by
  induction l with
  | nil => simp [dataSet,V.adjoin_iff]
  | cons a l ih =>
    simp only [dataSet,V.adjoin_iff,ih,List.mem_cons]
    tauto

theorem data_count (l : List V.obj) (s : Count V S) : Count V (dataSet V S l) := by
  induction l with
  | nil => exact union_bound (omegaInf V) s (Cross.single_count V _)
  | cons a l ih => exact union_bound (omegaInf V) ih (Cross.single_count V _)

end IU13B2.Dyadic.Fragment
