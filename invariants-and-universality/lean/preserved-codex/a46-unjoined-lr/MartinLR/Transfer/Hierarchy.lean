import MartinLR.Transfer.Clopen
import MartinLR.Hyp.Marks

/-! Literal compatibility with the full row order and joined marks in
the hierarchy provider. The position of a suffix bit is cp i j. Its
position in the first-row product is S (ev (cp i j)). -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes



namespace Hierarchy
open MartinLR.Hyp
variable {K a x r y t : Real M} {P : Real M → Prop}
  {G : FirstJump.AttainmentInternal.Graph M}

def order (h : Full K) : BitOrder M where
  lt := Lt K
  definable := fun i j => ltD (RV.const _) i j
  ir := h.1.1.2.1
  trans := fun g v => h.1.1.2.2.1 _ _ _ g v
  linear := fun i j => or_iff_not_imp_left.mpr (h.1.1.2.2.2 i j (h.2.1 i) (h.2.1 j))
  least := by
    rintro P d ⟨i,u⟩
    obtain ⟨j,_,v,w⟩ := h.1.least (P:=P) d ⟨i,h.2.1 i,u⟩
    exact ⟨j,v,w⟩

theorem bits_min (h : Full K) :
    (order h).rows.Minimum P x ↔ Marks.Minimum (bits K) P x := by
  constructor
  · rintro ⟨p,v⟩
    refine ⟨p,fun i y q l e => ?_⟩
    exact (bit_cases _ _).resolve_left fun g =>
      v y q ⟨i,fun j t => (l j ((bit_order _ _ _).mpr t)).symm,g,e⟩
  rintro ⟨p,v⟩
  refine ⟨p,fun y q b => ?_⟩
  obtain ⟨i,l,g,e⟩ := b
  exact nz ((v i y q (fun j t => (l j ((bit_order _ _ _).mp t)).symm) e).symm.trans g)

theorem first_min : Least P x ↔ Marks.Minimum (natural M) P x := by
  constructor
  · exact fun p => ⟨p.1,fun i y q l => Pool.lex_min p q i
      (fun j t => l j ((natLt _ _).mpr t))⟩
  rintro ⟨p,v⟩
  refine ⟨p,fun _ y q i _ e z => ?_⟩
  exact (bit_cases _ _).resolve_right fun t =>
    nz ((v i y q (fun j l => e j ((natLt _ _).mp l)) t).symm.trans z)

theorem effective : PathClass x P ↔ Marks.Effective x P := by
  constructor
  · rintro ⟨T,u,v⟩
    refine ⟨bit T,u,fun y => (v y).trans ⟨fun e n d => nz ((e n).symm.trans d),
      fun e n => (bit_cases _ _).resolve_left (e n)⟩⟩
  rintro ⟨f,u,v⟩
  obtain ⟨T,d,e⟩ := check_real (Check.eq u (kon 0)).neg
  refine ⟨T,d,fun y => (v y).trans ?_⟩
  simp only [bit_one (a:=T),e]

def joined (K : Real M) := sumOrd (natural M) (bits K)

theorem together (h : Full K) :
    Marks.Minimum (joined K) P (join a t) ↔
      Least (fun b => ∃ s, P (join b s)) a ∧
      (order h).rows.Minimum (fun s => P (join a s)) t := by
  rw [first_min,bits_min h]
  constructor
  · rintro ⟨v,p⟩
    refine ⟨⟨⟨t,v⟩,?_⟩,⟨v,?_⟩⟩
    · rintro i b ⟨s,q⟩ u l
      have e := p (ev i) (join b s) q
      rw [ev,(join_spec a t i).1,(join_spec b s i).1] at e
      apply e _ l
      intro j w
      obtain ⟨j,rfl|rfl⟩ := parity j
      · rw [ev,(join_spec a t j).1,(join_spec b s j).1]
        exact u _ ((ee _ _ _ _).mp w)
      have r := sum_full (natFull M) (bits_full h)
      exact (r.1.1.2.1 _ (r.1.1.2.2.1 _ _ _ w (eo _ _ _ _))).elim
    intro i b q u l
    have e := p (S (ev i)) (join a b) q
    rw [ev,(join_spec a t i).2,(join_spec a b i).2] at e
    apply e _ l
    intro j w
    obtain ⟨j,rfl|rfl⟩ := parity j
    · rw [ev,(join_spec a t j).1,(join_spec a b j).1]
    rw [ev,(join_spec a t j).2,(join_spec a b j).2]
    exact u _ ((oo _ _ _ _).mp w)
  rintro ⟨v,p⟩
  have g := Marks.append_min (Q:=P) v p
  refine ⟨p.1,fun i y q => g.2 i y ⟨?_,q⟩⟩
  exact ⟨Marks.right y,by rwa [Marks.joined]⟩

open Pool

def UnionAt (G : FirstJump.AttainmentInternal.Graph M) (x y : Real M) :=
  ∃ r, G x r y ∧ ¬ RR.Internal.Joint.JointOpen x 0 r

theorem union_class (d : PathClass x (Whole G x)) : PathClass x (UnionAt G x) := by
  let f := PathClass.Map.input x
  unfold UnionAt
  simpa only [Whole,even_join,odd_join,UnionAt] using (d.pre (f.right.pair f.left)).proj

theorem marked (h : Full K) :
    Marked (order h).rows G x r a t ↔
    Marks.Minimum (joined K) (G x r) (join a t) ∧ MartinLof (join x r) (join a t) := by
  rw [together h]
  exact ⟨fun g => ⟨⟨g.1,g.2.1⟩,g.2.2⟩,fun g => ⟨g.1.1,g.1.2,g.2⟩⟩

/-- Minimize the suffix across the attaining sections too. The
resulting joined point is a genuine hierarchy mark over x. -/
theorem global_mark (h : Full K) (d : PathClass x (Whole G x))
    (v : Least (FirstRows G x) a)
    (m : ∀ r, ∃ b t, Marked (order h).rows G x r b t) :
    ∃ t, Marks.RandomMark x (joined K) (join a t) ∧
      Marks.Minimum (joined K) (UnionAt G x) (join a t) ∧
      ∃ r, Suffix G x a r t ∧ Marked (order h).rows G x r a t := by
  have c := union_class d
  have j := suffix_closed d a
  let O := (order h).rows
  let E := fun t => ∃ r, Suffix G x a r t
  have r : PathClass (join x a) E := by
    unfold JointClass at j
    let f := PathClass.Map.input (join x a)
    simpa only [E,even_join,odd_join] using (j.pre (f.right.pair f.left)).proj
  obtain ⟨s,z,u⟩ := v.1
  obtain ⟨t,p⟩ := O.minimum_exists r.region r.closed ⟨z,s,u⟩
  obtain ⟨r,b⟩ := p.1
  obtain ⟨_,_,y,g,f,_⟩ := attain v ⟨t,b⟩ (m r)
  have e := f.unique (show O.Minimum (Suffix G x a r) t from
    ⟨b,fun w l => p.2 w ⟨r,l⟩⟩)
  subst y
  have w : Marks.Minimum (joined K) (UnionAt G x) (join a t) := by
    apply (together h).mpr
    refine ⟨⟨⟨t,r,b⟩,?_⟩,p⟩
    rintro n b ⟨t,r,k⟩
    exact v.2 n _ ⟨r,t,k⟩
  exact ⟨t,⟨random_lower (join_l _ _) g.2.2,_,effective.mp c,w⟩,w,r,b,g⟩

end Hierarchy
end MartinLR.Transfer
