import IU1643DPowers

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

def levels := graph (encode ℕ) (fun n => imageV (L n))
def chartData : Set V :=
  insert levels (insert natOrder (insert (cuts K) (insert (sorted K)
    (Set.range (fun n => cuts (L n)) ∪ Set.range (fun n => sorted (L n))))))

theorem small_charts : chartData.Countable :=
  (((((Set.countable_range _).union (Set.countable_range _)).insert _).insert _).insert _).insert _

/-- Cardinal witnesses at the actual three parameters. The first
carrier is ordered as ω. The next levels have no surjection from
their predecessors, and each proper initial segment embeds into the
preceding level. Every proper color segment embeds into some finite
level. Each lower power set admits a catalog at another finite level. -/
structure Profile (W : V) (M : Set V) : Prop where
  inModel : rows M ∈ W ∧ cols M ∈ W ∧ colors M ∈ W ∧ πM M natOrder ∈ W
  naturals : Function.Injective (N M) ∧ (∀ z, z ∈ rows M ↔ ∃ n, N M n = z) ∧
    ∀ n m, ZFSet.pair (N M n) (N M m) ∈ πM M natOrder ↔ n ≤ m
  sequenceIn : ∃ F ∈ W, ∀ z, z ∈ F ↔ ∃ n, z = ZFSet.pair (N M n) (lower M n)
  levelsIn : ∀ n, lower M n ∈ W
  base : EmbedsIn W (rows M) (lower M 0) ∧ EmbedsIn W (lower M 0) (rows M)
  columns : cols M = lower M 1
  increase : ∀ n, EmbedsIn W (lower M n) (lower M (n+1)) ∧ NoSurj W (lower M n) (lower M (n+1))
  successors : ∀ n, SmallCuts W (lower M (n+1)) (· = lower M n)
  colorLower : ∀ n, EmbedsIn W (lower M n) (colors M)
  colorUpper : SmallCuts W (colors M) (fun q => ∃ n, q = lower M n)
  powerSets : ∀ n, Catalog (some W) (lower M n) (lower M (max 2 (n+1)))

variable {D : Book} {M : Set V} {G : Set P}

theorem trace_levels (g : Ground D M G) (d : Domains M) (z : V) :
    z ∈ πM M levels ↔ ∃ n, z = ZFSet.pair (N M n) (lower M n) := by
  constructor
  · intro h
    obtain ⟨u,_,w,rfl⟩ := (mem_π ..).mp h
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp w
    exact ⟨n,π_pair g (d.nat n) (d.lower n)⟩
  · rintro ⟨n,rfl⟩
    exact (mem_π ..).mpr ⟨_,pair_in g (d.nat n) (d.lower n),ZFSet.mem_range_self n,
      π_pair g (d.nat n) (d.lower n)⟩

theorem cardinal_profile (g : Ground D M G) (d : Domains M) (sub : groundData ⊆ M)
    (chart : chartData ⊆ M) (pres : ExtensionCardinals g)
    {W : V} (incl : world g ⊆ W) (inside' : W ⊆ extensionM g)
    (p : ∀ n, Catalog (some W) (lower M n) (lower M (max 2 (n+1)))) : Profile W M := by
  simp only [groundData,Set.insert_subset_iff,Set.singleton_subset_iff] at sub
  obtain ⟨_,_,_,_,b,c,r⟩ := sub
  simp only [chartData,Set.insert_subset_iff,Set.union_subset_iff] at chart
  obtain ⟨fl,o,ck,ok,cl,ol⟩ := chart
  have r' : imageV ℕ ∈ M := r
  have b' : imageV K ∈ M := b
  have sz : #ℕ = #(L 0) := by rw [label_card,mk_nat,Nat.cast_zero,aleph_zero]
  refine ⟨⟨incl (π_world g r),incl (π_world g c),incl (π_world g b),incl (π_world g o)⟩,
    ⟨?_,?_,refl_order g d⟩,⟨_,incl (π_world g fl),trace_levels g d⟩,
    fun n => incl (π_world g (d.lower n)),⟨size_in g incl r' (d.lower _) sz.le,
    size_in g incl (d.lower _) r' sz.ge⟩,?_,fun n =>
    ⟨size_in g incl (d.lower _) (d.lower _) (jump n).le,no_surj g inside' pres n⟩,
    ?_,fun n => size_in g incl (d.lower n) b' (lower_limit n).le,?_,p⟩
  · exact fun i j e => (encode ℕ).injective (π_inj g (d.nat i) (d.nat j) e)
  · intro z
    constructor
    · intro h
      obtain ⟨n,_,e⟩ := lift_axis h
      exact ⟨n,e⟩
    · rintro ⟨n,rfl⟩
      exact node_axis (d.nat n)
  · have h : L 1 = A := congrArg Label (congrArg Cardinal.aleph (Nat.cast_one (R := Ordinal.{0})))
    unfold lower
    rw [h]; rfl
  · intro n
    apply cuts_in g incl d (ol ⟨n+1,rfl⟩) (cl ⟨n+1,rfl⟩)
    intro x
    refine ⟨n,rfl,?_⟩
    have h := small_interval x
    rw [lower_jump n,lt_succ_iff] at h
    exact h
  · apply cuts_in g incl d ok ck
    intro x
    obtain ⟨n,h⟩ := below_limit ((small_interval x).trans_eq (label_card _))
    exact ⟨n,⟨n,rfl⟩,h⟩

end
end InvariantsUniversality.FixedMoving.Decoder
