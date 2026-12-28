import IntervalCoding1636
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
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

open IU16410.Construct (sep sep_iff)
namespace TestsAt
variable (c : TestsAt V)

theorem pattern {α : V.obj → V.obj} (d : DF (singleC V) α) (s : c.Seen H F α)
    (m : V.Map I X V.omegaTwo) (w : ∀ x, V.mem x X → V.ev J (V.ev I x) = x)
    (a : V.sub (c.tuples H) X) :
    ∃ A, Pattern V (c.code J H) F A := by
  obtain ⟨A,f,g⟩ := V.func V.omegaTwo V.omegaTwo (fun i => V.ev I (α i)) ((DF.const _ _).ev d)
    (fun i hi => ev_mem m (a _ (s.1 _ hi)))
  have e (i) (hi : V.mem i V.omegaTwo) : V.ev J (V.ev A i) = α i := by
    rw [g _ hi,w _ (a _ (s.1 _ hi))]
  refine ⟨A,f,?_,?_⟩
  · intro i j hj ij
    have hi := (inf_two V).1.1.1 _ hj _ ij
    simp only [code,R0,R1,arg,IU16410.Sets.atPair,π₀_pair,π₁_pair]
    have l := pair_mem (ev_mem f hi) (ev_mem f hj)
    constructor
    · intro n
      apply (sep_iff (c.d2test c.d0 J (DF.const _ H) (DF.input V)) _).mpr
      refine ⟨l,?_⟩
      simp only [test2,π₀_pair,π₁_pair,e i hi,e j hj]
      exact ⟨s.1 _ hi,s.1 _ hj,(s.2.1 i j hj ij).1 n⟩
    intro n
    apply (sep_iff (c.d2test c.d1 J (DF.const _ H) (DF.input V)) _).mpr
    refine ⟨l,?_⟩
    simp only [test2,π₀_pair,π₁_pair,e i hi,e j hj]
    exact ⟨s.1 _ hi,s.1 _ hj,(s.2.1 i j hj ij).2 n⟩
  intro i j k hk jk ij u
  have hj := (inf_two V).1.1.1 _ hk _ jk
  have hi := (inf_two V).1.1.1 _ hj _ ij
  simp only [code,S3,res,IU16410.Sets.atPair,π₁_pair]
  apply (sep_iff (c.d3test J (DF.const _ H) (DF.input V)) _).mpr
  refine ⟨pair_mem (pair_mem (ev_mem f hi) (ev_mem f hj)) (ev_mem f hk),?_⟩
  simp only [test3,π₀_pair,π₁_pair,e i hi,e j hj,e k hk]
  exact s.2.2 i j k hk jk ij u

theorem bound (g : Guesses V D) (u : ScaleAt V T)
    (small : ∀ H, V.mem H U → V.AtMost (c.tuples H) V.omegaTwo)
    (test : ∀ H, V.mem H U → c.Excludes H)
    (covers : ∀ F, ∃ H, V.mem H U ∧ ∃ α, DF (singleC V) α ∧ c.Seen H F α) :
    V.AtMost T U := by
  by_cases b : V.AtMost U V.omegaTwo
  · obtain ⟨X,x,y⟩ := common_space c.dom b small
    obtain ⟨I,J,m,w⟩ := Palette.inverse x
    obtain ⟨Z,z,j⟩ := image_family (c.codeDF J) U
    apply IU16410.ZFCModel.trans _ j
    apply interval_bound g u
    · intro p hp
      obtain ⟨H,h,rfl⟩ := (z _).mp hp
      exact c.horn (test H h) J
    intro F
    obtain ⟨H,h,α,d,s⟩ := covers F
    exact ⟨_,(z _).mpr ⟨H,h,rfl⟩,c.pattern d s m w (y H h)⟩
  obtain ⟨_,j,_,k⟩ := critical_size u.1 b
  exact IU16410.ZFCModel.trans k (sub_bound j)

end TestsAt
end Interval
end IU1636.Relative
