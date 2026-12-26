import IU862NativeTailClosedSections

/-! Algebra of an arbitrary actual Borel probability on the model's
Cantor space. In contrast to numerical_product_continuity_* these
lemmas apply to an input row law, not a canonical outer extension. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6700000
set_option maxRecDepth 6900

def TwoRoster (M : Model.{u}) (A B : M.obj) :=
  InternalGraph M M.omega (fun i => if i = (0 : N M).v then A else if i = (1 : N M).v then B else M.empty)

theorem twoRoster_graph (A B : M.obj) :
    GraphOn M M.omega (TwoRoster M A B)
      (fun i => if i = (0 : N M).v then A else if i = (1 : N M).v then B else M.empty) :=
  internal_graph_spec (V.ite ((V.root M).eq (V.const (0 : N M).v)) (V.const A)
    (V.ite ((V.root M).eq (V.const (1 : N M).v)) (V.const B) (V.const _)))

theorem twoRoster_read (A B : M.obj) (i : N M) :
    read M (TwoRoster M A B) i.v = if i = 0 then A else if i = 1 then B else M.empty := by
  rw [at_read (twoRoster_graph A B) i.ok]
  have e (j : N M) : i.v = j.v ↔ i = j := ⟨N.ext,congrArg N.v⟩
  simp only [e]

theorem borel_empty (M : Model.{u}) : M.mem M.empty (ActualBorel M) :=
  actualBorel_open ⟨(clopen_empty M).1,tapeLocal_open (clopen_empty M).2.choose_spec⟩

theorem twoRoster_borel {A B : M.obj} (a : M.mem A (ActualBorel M)) (b : M.mem B (ActualBorel M)) :
    Maps M M.omega (ActualBorel M) (TwoRoster M A B) := by
  apply maps_of_graph (twoRoster_graph A B)
  intro i _
  split
  · exact a
  · split
    · exact b
    · exact borel_empty M

theorem twoRoster_union {A B : M.obj} (a : M.sub A (IU882.C M)) (b : M.sub B (IU882.C M)) :
    RosterUnion M (TwoRoster M A B) = TapeUnion M A B := by
  apply M.ext
  intro x
  rw [rosterUnion_spec,tapeUnion_spec]
  constructor
  · rintro ⟨_,i,h⟩
    rw [twoRoster_read] at h
    split at h
    · exact .inl h
    · split at h
      · exact .inr h
      · exact (M.empty_spec _ h).elim
  · rintro (h|h)
    · exact ⟨a x h,0,by rwa [twoRoster_read,ite_eq_left rfl]⟩
    · exact ⟨b x h,1,by rwa [twoRoster_read,ite_eq_right (@nz M),ite_eq_left rfl]⟩

theorem twoRoster_disjoint {A B : M.obj} (h : ∀ x, ¬ (M.mem x A ∧ M.mem x B)) :
    DisjointRoster M (TwoRoster M A B) := by
  intro i j ij x both
  have a := both.1
  have b := both.2
  rw [twoRoster_read] at a b
  split at a
  · split at b
    · exact (lt0 _ (by rwa [‹j = 0›] at ij)).elim
    · split at b
      · exact h _ ⟨a,b⟩
      · exact (M.empty_spec _ b).elim
  · split at a
    · rename_i i1
      split at b
      · exact (lt0 _ (by rwa [‹j = 0›] at ij)).elim
      · split at b
        · exact ir (1 : N M) (by rwa [i1,‹j = 1›] at ij)
        · exact (M.empty_spec _ b).elim
    · exact (M.empty_spec _ a).elim

theorem borel_union_two {A B : M.obj} (a : M.mem A (ActualBorel M)) (b : M.mem B (ActualBorel M)) :
    M.mem (TapeUnion M A B) (ActualBorel M) := by
  rw [← twoRoster_union ((actualBorel_spec _).mp a).1 ((actualBorel_spec _).mp b).1]
  exact (actualBorel_sigma M).2.2.2 _ (twoRoster_borel a b)

theorem borel_diff_two {A B : M.obj} (a : M.mem A (ActualBorel M)) (b : M.mem B (ActualBorel M)) :
    M.mem (ClopenDiff M A B) (ActualBorel M) := by
  let X := IU882.C M
  have e : ClopenDiff M X (TapeUnion M (ClopenDiff M X A) B) = ClopenDiff M A B := by
    apply M.ext
    intro t
    simp only [clopenDiff_spec,tapeUnion_spec]
    exact ⟨fun ⟨c,k⟩ => ⟨Classical.byContradiction (fun no => k (.inl ⟨c,no⟩)),
      fun h => k (.inr h)⟩,fun ⟨d,k⟩ => ⟨((actualBorel_spec _).mp a).1 t d,
        fun h => h.elim (fun n => n.2 d) k⟩⟩
  rw [← e]
  exact (actualBorel_sigma M).2.2.1 _ (borel_union_two ((actualBorel_sigma M).2.2.1 _ a) b)

theorem probability_add_two {μ A B : M.obj} (m : BorelProbability M μ)
    (a : M.mem A (ActualBorel M)) (b : M.mem B (ActualBorel M))
    (disj : ∀ x, ¬ (M.mem x A ∧ M.mem x B)) :
    read M μ (TapeUnion M A B) = CutAdd M (read M μ A) (read M μ B) := by
  let G := TwoRoster M A B
  let L := Values M μ G
  have g := twoRoster_borel a b
  have l : Maps M M.omega (NumberCuts M) L := by
    have b := internal_graph_spec (I:=M.omega) ((V.const μ).rd ((V.const G).rd (V.root M)))
    exact maps_of_graph b (fun _ e => m.1.2 _ (g.2 _ e))
  have ra := m.1.2 _ a
  have rb := m.1.2 _ b
  have va : read M L (0 : N M).v = read M μ A := by
    rw [values_read,twoRoster_read,ite_eq_left rfl]
  have vb : read M L (1 : N M).v = read M μ B := by
    rw [values_read,twoRoster_read,ite_eq_right (@nz M),ite_eq_left rfl]
  have zero : SumTo M L 0 = M.empty := sumTo_zero l
  have one : SumTo M L 1 = read M μ A := by
    change SumTo M L (S 0) = _
    rw [sumTo_succ l,zero,va,cutAdd_comm (numerical_zero M) ra,cut_add_zero ra]
  have two : SumTo M L (S 1) = CutAdd M (read M μ A) (read M μ B) := by
    rw [sumTo_succ l,one,vb]
  have stop (n : N M) : 1 < n → SumTo M L n = CutAdd M (read M μ A) (read M μ B) := by
    apply D.ind (r:=fun n => (1 : N M) < n → SumTo M L n = CutAdd M (read M μ A) (read M μ B)) _ _ _ n
    · let j := Num.norm (V.root M)
      exact ((Num.const 1).lt j).imp ((vSumTo (V.const L) j).eq (V.const _))
    · exact fun h => (lt0 1 h).elim
    · intro j ih h
      rcases ltS.mp h with e|k
      · rw [← e]; exact two
      · have z : read M L j.v = M.empty := by
          have nj : j ≠ 1 := fun e => ir _ (e ▸ k)
          have nz : j ≠ 0 := fun e => lt0 _ (e ▸ k)
          rw [values_read,twoRoster_read,ite_eq_right nz,ite_eq_right nj,m.2.1]
        rw [sumTo_succ l,ih k,z,cut_add_zero (cutAdd_mem ra rb)]
  have su : CountableCutSum M L = CutAdd M (read M μ A) (read M μ B) := by
    apply M.ext
    intro z
    rw [countableCutSum_has]
    refine ⟨?_,fun h => ⟨S 1,by rwa [two]⟩⟩
    rintro ⟨i,e⟩
    rcases split_lt (1 : N M) i with k | k
    · rwa [stop _ k] at e
    · rcases k with rfl | t
      · rw [one] at e
        exact cut_add_increasing ra rb _ e
      · have z0 : i = 0 := (ltS.mp t).resolve_right (lt0 i)
        rw [z0,zero] at e
        exact (M.empty_spec z e).elim
  have Y := m.2.2.2 G g (twoRoster_disjoint disj)
  rwa [twoRoster_union ((actualBorel_spec _).mp a).1 ((actualBorel_spec _).mp b).1,su] at Y

theorem probability_mono {μ A B : M.obj} (m : BorelProbability M μ)
    (a : M.mem A (ActualBorel M)) (b : M.mem B (ActualBorel M)) (sub : M.sub A B) :
    M.sub (read M μ A) (read M μ B) := by
  let D := ClopenDiff M B A
  have e : TapeUnion M A D = B := by
    apply M.ext
    intro x
    simp only [tapeUnion_spec,D,clopenDiff_spec]
    constructor
    · exact fun h => h.elim (sub _) And.left
    · intro h
      by_cases l : M.mem x A
      · exact .inl l
      · exact .inr ⟨h,l⟩
  have z := probability_add_two m a (borel_diff_two b a)
    (fun x h => ((clopenDiff_spec _ _ _).mp h.2).2 h.1)
  rw [e] at z
  rw [z]
  exact cut_add_increasing (m.1.2 _ a) (m.1.2 _ (borel_diff_two b a))

theorem probability_complement_sum {μ A : M.obj} (m : BorelProbability M μ)
    (a : M.mem A (ActualBorel M)) :
    CutAdd M (read M μ A) (read M μ (ClopenDiff M (IU882.C M) A)) = CutOne M := by
  have e : TapeUnion M A (ClopenDiff M (IU882.C M) A) = IU882.C M := by
    apply M.ext
    intro x
    simp only [tapeUnion_spec,clopenDiff_spec]
    constructor
    · exact fun h => h.elim (((actualBorel_spec _).mp a).1 x) And.left
    · intro h
      by_cases l : M.mem x A
      · exact .inl l
      · exact .inr ⟨h,l⟩
  have l := probability_add_two m a ((actualBorel_sigma M).2.2.1 _ a)
    (fun x h => ((clopenDiff_spec _ _ _).mp h.2).2 h.1)
  rw [e,m.2.2.1] at l
  exact l.symm

end IU862.Native.Arithmetic
end
