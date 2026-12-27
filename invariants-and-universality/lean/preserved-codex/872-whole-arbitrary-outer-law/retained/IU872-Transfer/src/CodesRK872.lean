import Graphs872
import Outer872

/-!
Both RK comparisons and the universal witness quantifier in §8.7.2.
U is on S, W is on D and E is on F. Q and R are the two internal
surjections from the raw arrays. These equivalences do not use any
assumption on the origin of the three laws.
-/
namespace IU872.ZF.Ops
universe u

variable {V : Type u} {M : Ops V}
variable {X Y D F q r S U W T E : V} (Z : M.Model)
variable (Q : M.Cover q X D) (R : M.Cover r Y F)

def RawTest (p : M.El F → Prop) :=
  M.Internal Y (fun y => p (R.1.eval y))

def RawBelow (S U E : V) :=
  ∃ f, OuterGraph R S f ∧
    ∀ p, RawTest R p → (M.Mass S U (fun s => p (f s)) ↔ M.Mass F E p)

include Z in
/-- The entire exceptional block is one image. -/
theorem raw_below_iff (te : M.Sub E (M.pow F)) :
    M.RK S F U E ↔ RawBelow R S U E := by
  rw [Z.rk_iff te]
  apply exists_congr
  intro f
  refine and_congr (outer_graph_iff Z R S f).symm ?_
  exact ⟨fun h p hp => h p ((test_iff Z R p).mp hp),
    fun h p hp => h p ((test_iff Z R p).mpr hp)⟩

def RawWitness (S U W E : V) (f : M.El (Z.prod S D) → M.El F) :=
  JointGraph Z Q R S f ∧ ∀ p, RawTest R p →
    (M.Mass S U (fun s => M.Mass D W (fun x => p (f (Z.pack s x)))) ↔ M.Mass F E p)

/-- For each map, the code condition and pushforward tests together
are equivalent to representation by a realizing graph in the model. -/
theorem raw_witness_iff (t : Z.Tensor S D U W T) (te : M.Sub E (M.pow F))
    (f : M.El (Z.prod S D) → M.El F) :
    RawWitness Z Q R S U W E f ↔
    ∃ g, M.MapRep (Z.prod S D) F f g ∧ M.Push (Z.prod S D) F T g E := by
  constructor
  · rintro ⟨hg,hp⟩
    obtain ⟨g,h⟩ := (joint_graph_iff Z Q R S f).mp hg
    refine ⟨g,h,(Z.push_iff te h).mpr ?_⟩
    intro p hi
    have ht := Z.tensor_mass t (Z.map_pull ⟨g,h⟩ hi)
    exact ht.trans (hp p ((test_iff Z R p).mpr hi))
  · rintro ⟨g,h,hp⟩
    refine ⟨(joint_graph_iff Z Q R S f).mpr ⟨g,h⟩,?_⟩
    intro p hc
    have hi := (test_iff Z R p).mp hc
    have ht := Z.tensor_mass t (Z.map_pull ⟨g,h⟩ hi)
    exact ht.symm.trans ((Z.push_iff te h).mp hp p hi)

/-- The left-hand side of the printed equivalence, with internally
coded laws and internally coded representatives. -/
theorem raw_rk_iff (t : Z.Tensor S D U W T) (te : M.Sub E (M.pow F)) :
    M.RK (Z.prod S D) F T E ↔ ∃ f, RawWitness Z Q R S U W E f := by
  constructor
  · rintro ⟨g,hg,hp⟩
    exact ⟨hg.eval,(raw_witness_iff Z Q R t te _).mpr ⟨g,hg.rep,hp⟩⟩
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg,hp⟩ := (raw_witness_iff Z Q R t te f).mp hf
    exact ⟨g,hg.1,hp⟩

/-- The universal claim can be transported for any assertion P about
the extensional action of a realizing graph. -/
theorem raw_every_iff (t : Z.Tensor S D U W T) (te : M.Sub E (M.pow F))
    (P : (M.El (Z.prod S D) → M.El F) → Prop) :
    (∀ g, ∀ h : M.IsFun g (Z.prod S D) F, M.Push (Z.prod S D) F T g E → P h.eval) ↔
      ∀ f, RawWitness Z Q R S U W E f → P f := by
  constructor
  · intro all f hf
    obtain ⟨g,hg,hp⟩ := (raw_witness_iff Z Q R t te f).mp hf
    have e : hg.1.eval = f :=
      funext fun x => (hg.iff_app x _).mp (hg.1.rep.2 x)
    exact (congrArg P e).mp (all _ hg.1 hp)
  · intro all g h hp
    exact all _ ((raw_witness_iff Z Q R t te _).mpr ⟨g,h.rep,hp⟩)

end IU872.ZF.Ops
