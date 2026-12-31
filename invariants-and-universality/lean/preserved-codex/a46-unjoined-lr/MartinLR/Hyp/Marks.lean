import MartinLR.Hyp.Sum
import MartinLR.Hyp.Projection
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

namespace Marks
open RR.Internal
variable {P Q : Real M → Prop} {o a z : Real M}

/-- A relative decidable rejection predicate on finite prefixes. -/
def Effective (x : Real M) (P : Real M → Prop) :=
  ∃ f : Fn M, Computes (bit x) f ∧ ∀ y, P y ↔ ∀ n, f (Cyl y n) ≠ 0

/-- o orders the bit positions. For a row order I use bits I. -/
def RandomMark (x o y : Real M) :=
  MartinLof x y ∧ ∃ P, Effective x P ∧ Minimum o P y

theorem Effective.region (p : Effective x P) : Region M P := by
  obtain ⟨f,h,e⟩ := p
  intro Γ A X y
  apply D.congr _ (fun z => (e (X z)).symm)
  apply D.allN
  exact (((FnV.fixed h.1).call (cylD y.up (Num.norm (V.last A)))).eq (Num.const _)).neg

theorem Effective.closed (p : Effective x P) : ClosedSet P := by
  obtain ⟨f,_,v⟩ := p
  intro y q
  rw [v] at q
  obtain ⟨n,u⟩ := not_forall.mp q
  exact ⟨n,fun z h t => u (by rw [cyl_eq h];exact (v z).mp t n)⟩

theorem Effective.inter (p : Effective x P) (q : Effective x Q) :
    Effective x (fun z => P z ∧ Q z) := by
  obtain ⟨f,a,b⟩ := p
  obtain ⟨g,c,d⟩ := q
  refine ⟨_,a.ifz (Computes.kon 0) c,fun y => ?_⟩
  dsimp only
  rw [b,d]
  constructor
  · rintro ⟨u,v⟩ n
    rw [ite_eq_right (u n)]; exact v n
  intro e
  have t (n) : f (Cyl y n) ≠ 0 := fun l => e n (ite_eq_left l)
  exact ⟨t,fun n => by simpa only [ite_eq_right (t n)] using e n⟩

theorem universal_effective (x : Real M) (j : N M) :
    Effective x (fun z => ¬OpenAt (Joint.test x) j z) := by
  open Computes in
    have h := Computes.tab (r:=fun _ => bit x) ident.left
      ((Computes.self (bitIn x)).ap ident.right)
    have d : Check (bit x) (fun w => stage (Joint.test x) j (lo w) (sample w)) := by
      apply (Joint.stage_check h (kon j) ident.left ident).congr
      intro w
      exact (Joint.same_stage (agreeCyl (sample_mem (Cyl x (lo w)))) _ _).symm
    refine ⟨_,d,fun z => ?_⟩
    dsimp only
    rw [covered]
    constructor
    · intro v n e
      have q := zero_test.mp e
      rw [Cyl,lo_tab] at q
      have t := agreeCyl (sample_mem (Cyl z n))
      exact v ⟨n,stageL _ _ _ _ _ (fun i l => (t i l).symm) q⟩
    rintro v ⟨n,t⟩
    apply v n
    apply zero_test.mpr
    rw [Cyl,lo_tab]
    exact stageL _ _ _ _ _ (agreeCyl (sample_mem _)) t

def left (z : Real M) := tape (fun i => bit z (ev i))
def right (z : Real M) := tape (fun i => bit z (S (ev i)))

theorem left_bit (z : Real M) (i : N M) : bit (left z) i = bit z (ev i) := by
  have a : Inside (fun i => bit z (ev i)) :=
    (Computes.ap (TLe.refl z) (Computes.ident.add Computes.ident)).1
  rw [left,a.bit_tape,bit_bool]

theorem right_bit (z : Real M) (i : N M) : bit (right z) i = bit z (S (ev i)) := by
  have a : Inside (fun i => bit z (S (ev i))) :=
    (Computes.ap (TLe.refl z) (Computes.ident.add Computes.ident).succ).1
  rw [right,a.bit_tape,bit_bool]

theorem left_join (a b : Real M) : left (join a b) = a :=
  Real.by_bit (fun i => (left_bit _ _).trans (join_spec a b i).1)

theorem joined (z : Real M) : join (left z) (right z) = z := by
  apply Real.by_bit
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · exact (join_spec _ _ j).1.trans (left_bit _ _)
  exact (join_spec _ _ j).2.trans (right_bit _ _)

theorem left_prefix (z : Real M) (n : N M) :
    Cyl (left (sample (Cyl z n))) (rank n) = Cyl (left z) (rank n) := by
  apply cyl_eq
  intro i l
  rw [left_bit,left_bit]
  apply Eq.symm
  apply agreeCyl (sample_mem (Cyl z n))
  rcases parity n with ⟨j,rfl|rfl⟩ <;> simp only [rank,div_even,div_odd,lo_cp] at l
  · exact trans (next _) (evlt l)
  exact trans (trans (next _) (evlt l)) (next _)

theorem Effective.left (p : Effective x P) : Effective x (fun z => P (Marks.left z)) := by
  obtain ⟨f,h,e⟩ := p
  have a : Computes (bit x) (fun w => Cyl (Marks.left (sample w)) (rank (lo w))) := by
    apply Computes.tab (r:=fun w => bit (Marks.left (sample w)))
      ((compDiv (bit x)).ap Computes.ident.left).left
    apply (samplePC Computes.ident.left (Computes.ident.right.add Computes.ident.right)).cong
    exact fun _ => (left_bit _ _).symm
  refine ⟨_,h.ap a,fun z => ?_⟩
  dsimp only
  rw [e]
  constructor
  · intro t n
    simp only [Cyl,lo_tab]
    exact (show f (Cyl (Marks.left (sample (Cyl z n))) (rank n)) ≠ 0 from
      by rw [left_prefix];exact t _)
  intro t n
  have q := t (ev n)
  change f (Cyl (Marks.left (sample (Cyl z (ev n)))) (rank (lo (Cyl z (ev n))))) ≠ 0 at q
  have v : lo (Cyl z (ev n)) = ev n := lo_tab _ _
  rw [v,left_prefix,rank,div_even,lo_cp] at q
  exact q

theorem suffix_closed (q : ClosedSet Q) (a : Real M) :
    ClosedSet (fun z => Q (join a z)) := by
  intro y p
  obtain ⟨n,e⟩ := q _ p
  exact ⟨n,fun z l => e _ ((join_agree (fun _ _ => rfl) l).mono (leP _ _))⟩

/-- Old rows precede all new rows, with the two arrays interleaved by
the standard join. The order within each block is unchanged. -/
theorem append_min {b : Real M} (v : Minimum o P a) (u : Minimum b (fun z => Q (join a z)) y) :
    Minimum (sumOrd o b) (fun z => P (left z) ∧ Q z) (join a y) := by
  refine ⟨⟨by rw [left_join]; exact v.1,u.1⟩,fun i z p l t => ?_⟩
  rcases parity i with ⟨i,rfl|rfl⟩
  · have g : ∀ j, Lt o j i → bit a j = bit (left z) j := by
      intro j h
      exact ((join_spec _ _ j).1.symm.trans (l _ ((ee _ _ _ _).mpr h))).trans (left_bit _ _).symm
    exact (left_bit _ _).symm.trans
      (v.2 i _ p.1 g ((join_spec _ _ i).1.symm.trans t))
  have d : a = left z := Real.by_bit fun j =>
    ((join_spec _ _ j).1.symm.trans (l _ (eo _ _ _ _))).trans (left_bit _ _).symm
  have g : ∀ j, Lt b j i → bit y j = bit (right z) j := by
    intro j h
    exact ((join_spec _ _ j).2.symm.trans (l _ ((oo _ _ _ _).mpr h))).trans (right_bit _ _).symm
  exact (right_bit _ _).symm.trans
    (u.2 i _ (by dsimp only;rw [d,joined]; exact p.2) g ((join_spec _ _ i).2.symm.trans t))

/-- The section method avoids an appeal to a separate van Lambalgen
library. The old minimum survives restriction to a product universal level,
and minimization of its nonempty section makes the full point random. -/
theorem append_mark {K : Real M} (k : Full K) (v : RandomMark x o a) :
    ∃ y, RandomMark x (sumOrd o (bits K)) (join a y) := by
  obtain ⟨r,P,p,g⟩ := v
  obtain ⟨j,z,t⟩ := random_section r
  let Q := fun w => ¬OpenAt (Joint.test x) j w
  have q : Effective x Q := universal_effective _ _
  have d : Region M (fun w => Q (join a w)) :=
    fun w => q.region ((RV.const a).join w)
  obtain ⟨y,b⟩ := minimum (P:=fun w => Q (join a w)) (bits_full k) d
    (suffix_closed q.closed a) ⟨z,t⟩
  exact ⟨y,(Joint.test_exact _ _).mpr (fun h => b.1 (h j)),_,
    p.left.inter q,append_min (Q:=Q) g b⟩
end Marks
end MartinLR.Hyp
