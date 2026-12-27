import RowFinite

/-! §8.7.2. The entire reverse direction and the recorded disjoint
incidence and parameter tests are unconditional. The last disjunction
retains the two open support questions explicitly. -/
namespace IU872.ZF.ZFAD
universe u

section
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
variable {D q L I a J b S U T f : V}

theorem no_exceptional_lower (d : z.model.Degrees D q L) (B : z.model.ArrayData D q J b) :
    ¬ B.ExceptionalLower L :=
  fun bad => z.model.no_use_closed_failure (z.use_closed_of_exception d B bad)

theorem matching_reverse (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T) :
    z.model.ObjectRight S U D q I a J b →
    z.ops.RK (z.model.prod S (z.model.space I D)) (z.model.space J D) T B.law :=
  z.match_reverse d A B u t (z.array_zero_one d B)

theorem matching_table (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (pf : z.ops.Push (z.model.prod S (z.model.space I D)) (z.model.space J D) T f B.law) :
    ∃ K, z.ops.Sub K (z.model.prod I J) ∧ A.Recorded J S U L f K ∧
      z.ops.DisjointRows K ∧
      (∀ i j r v, z.ops.App K i j → z.ops.App a i r → z.ops.App b j v → z.model.TuringLe r v) ∧
      ∀ H, z.ops.Sub H (z.model.prod I J) → A.Recorded J S U L f H → H = K := by
  obtain ⟨K,sk,recK⟩ := A.incidence z.rounds u (z.array_ultra d A) B.subset L f
  obtain ⟨dis,bd⟩ := (z.match_obstruction d A B u t ff pf sk recK).resolve_right
    (z.no_exceptional_lower d B)
  exact ⟨K,sk,recK,dis,bd,fun _ sh recH => A.recorded_unique u sh sk recH recK⟩

theorem matching_rows (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (bad : A.RowFailure L) :
    (¬ z.ops.Finite I ∧ A.NoHead ∧ A.NoCollision) ∨ z.model.SoloFailure D q L := by
  rcases z.row_alternatives d A bad with head|solo
  · have joint := z.row_no_collision d A head
    exact .inl ⟨A.row_infinite joint,head,joint⟩
  · exact .inr solo

end

theorem matching_support
    {V : Type u} {E : V → V → Prop} (z : ZFAD E)
    {S U I a J b : V} (uV : z.ops.Ultra S U)
    (hi : z.ops.Sub I z.ops.N) (hj : z.ops.Sub J z.ops.N)
    (ha : z.ops.IsFun a I z.model.tape)
    (hb : z.ops.IsFun b J z.model.tape) :
    z.model.Transfer S U I a J b ∧
    ∀ D q L, z.model.Degrees D q L →
      ∀ (A : z.model.ArrayData D q I a)
        (B : z.model.ArrayData D q J b) (T : V),
        z.model.Tensor S (z.model.space I D) U A.law T →
        z.ops.Ultra (z.model.space I D) A.law ∧
        z.ops.Ultra (z.model.space J D) B.law ∧
        (A.ObjectStatement B S U L T ∨
          (¬ z.ops.Finite I ∧ A.NoHead ∧ A.NoCollision) ∨ z.model.SoloFailure D q L) := by
  obtain ⟨transfer,main⟩ := z.matching_narrow uV hi hj ha hb
  refine ⟨transfer,?_⟩
  intro D q L d A B T t
  refine ⟨z.array_ultra d A,z.array_ultra d B,?_⟩
  rcases main D q L d A B T t with yes|coin|vote|row
  · exact .inl yes.2.2
  · exact (z.no_coin_split coin).elim
  · exact (z.model.no_ballot_failure vote).elim
  · exact .inr (z.matching_rows d A row)

end IU872.ZF.ZFAD

