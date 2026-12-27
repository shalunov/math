import IU13BEarlyBank

/-! §13.B.1, lines 3472 and 3484–3491. The stream, closed piece and
both continuous functions all use the same supplied successor generic.
No family of dense tests for a new external sequence is postulated. -/
noncomputable section
namespace IU13B.Early
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Internal
open IU13B.Factor IU13B.Height ZFSet
variable {X Y : Z} {x y : Index → C}

def stream (t : Rank.Stage) := (generic_meets t.B t.H t.U.omega_mem t.hg).stream

def Hits (r : Stream) (j : ℕ) (x y : Index → C) : Set Index :=
  {i | ¬ E (x i) ∧ x i ∈ K r j ∧ y i = g r (x i)}

def Agreement (r : Stream) (x y : Index → C) :=
  ∃ j, ¬(Hits r j x y).Countable ∧ IsClosed (K r j) ∧ Continuous (h r j) ∧
    (∀ z ∈ K r j, h r j z = g r z) ∧
    ∃ u : Line.UnitSeg → Line.UnitSeg, Continuous u ∧
      (∀ z ∈ K r j, u (Line.binary z) = Line.binary (g r z)) ∧
      ∀ n, ∃ v : ℝ → ℝ, Continuous v ∧
        ∀ z ∈ K r j, v (Line.expand n (Line.binary z)) = Line.expand n (Line.binary (g r z))

theorem common_piece (t : Rank.Stage) (m : sequenceSet x y ∈ t.M)
    (small : ∀ z, {i | x i = z}.Countable) : Agreement (stream t) x y := by
  obtain ⟨j,big⟩ := one_piece t.H t.sep t.hg m small
  have fixed := (generic_meets t.B t.H t.U.omega_mem t.hg).fixed
  have e : {i | E (x i)}.Countable :=
    (Line.E_countable.biUnion fun z _ => small z).mono fun i hi =>
      Set.mem_iUnion.mpr ⟨x i,Set.mem_iUnion.mpr ⟨hi,rfl⟩⟩
  have many : ¬(Hits (stream t) j x y).Countable := by
    intro c
    apply big
    apply (e.union c).mono
    intro i hi
    by_cases a : E (x i)
    · exact Or.inl a
    · exact Or.inr ⟨a,hi⟩
  have closed := K_closed (stream t) j
  obtain ⟨u,cu,du⟩ := Line.extend_on_closed _ closed _ (g_continuousOn (stream t) j)
    (fun z _ => fixed z)
  refine ⟨j,many,closed,h_continuous _ _,fun _ hz => h_eq_g hz,u,cu,du,fun n => ?_⟩
  refine ⟨fun z => Line.expand n (u (Line.shrink n z)),
    (Line.continuous_expand n).comp (cu.comp (Line.continuous_shrink n)),fun z hz => ?_⟩
  dsimp only
  rw [Line.shrink_expand,du _ hz]

theorem agreement_of_banks (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) {G : Set s.P.Conditions} (hg : Generic s.P G)
    (mx : X ∈ extension s.P G) (my : Y ∈ extension s.P G) (hx : Slots X x) (hy : Slots Y y)
    (t : Rank.Stage) (sub : extension s.P G ⊆ t.M)
    (small : ∀ z, {i | x i = z}.Countable) : Agreement (stream t) x y :=
  common_piece t (sub (sequence_mem_of_values s sep rep m hg mx my hx hy)) small

theorem many_arguments {r : Stream} (a : Agreement r x y)
    (small : ∀ z, {i | x i = z}.Countable) :
    ∃ j, Continuous (h r j) ∧
      ¬{z | ¬ E z ∧ z ∈ K r j ∧ ∃ i, x i = z ∧ h r j z = y i}.Countable := by
  obtain ⟨j,big,_,c,e,_⟩ := a
  refine ⟨j,c,fun k => big ?_⟩
  apply (k.biUnion fun z _ => small z).mono
  rintro i ⟨free,l,b⟩
  exact Set.mem_iUnion.mpr ⟨x i,Set.mem_iUnion.mpr
    ⟨⟨free,l,i,rfl,(e _ l).trans b.symm⟩,rfl⟩⟩

theorem thin_of_injective (hx : Function.Injective x) (z : C) : {i | x i = z}.Countable := by
  have u : {i | x i = z}.Subsingleton := fun _ h _ k => hx (h.trans k.symm)
  exact u.countable

theorem partial_function (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) {G : Set s.P.Conditions} (hg : Generic s.P G)
    (mx : X ∈ extension s.P G) (my : Y ∈ extension s.P G)
    {D : Set C} (f : D → C) (e : Index ≃ D)
    (hx : Slots X (fun i => (e i).val)) (hy : Slots Y (fun i => f (e i)))
    (t : Rank.Stage) (sub : extension s.P G ⊆ t.M) :
    ∃ v : C → C, Continuous v ∧ ¬{z : C | ∃ hz : z ∈ D, v z = f ⟨z,hz⟩}.Countable := by
  have inj : Function.Injective (fun i => (e i).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  have small := thin_of_injective inj
  obtain ⟨j,c,big⟩ := many_arguments (agreement_of_banks s sep rep m hg mx my hx hy t sub small) small
  refine ⟨_,c,fun h => big (h.mono ?_)⟩
  rintro z ⟨_,_,i,rfl,k⟩
  exact ⟨(e i).property,k⟩

open InvariantsUniversality.BT13B InvariantsUniversality.BorelWadge

theorem rank_of_banks (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) {G : Set s.P.Conditions} (hg : Generic s.P G)
    (mx : X ∈ extension s.P G) (my : Y ∈ extension s.P G)
    (e : List ℕ ≃ ℕ) {D : Set Square} (d : Rank.Traces D) {f : C → Square} (hf : Continuous f)
    (hx : Slots X (Rank.x e f)) (hy : Slots Y (Rank.y e f))
    (t : Rank.Stage) (sub : extension s.P G ⊆ t.M) :
    cantorWF e ≠ f ⁻¹' D ∧ cantorWF e ≠ f ⁻¹' Dᶜ :=
  Rank.both e d hf t (sub (sequence_mem_of_values s sep rep m hg mx my hx hy))

end IU13B.Early
