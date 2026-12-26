import IU1643DInternal

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P}

def GuestId := Index gi (encode K)
def codeId : Index gi (encode K) ↪ V := indexMap gi (encode K)
def target (D : Book) := normalize D gi (encode K) k₀

/-- Choosing the data of the host, maps and all their deciding sets
requires only a finite set of ground parameters. Its definition is
independent of the filter and of the eventual countable submodel. -/
theorem decoder_seed (hs : κ₀.IsStrongLimit) (onto : Function.Surjective D) :
    ∃ S : Set V, S.Countable ∧ ∀ M G, ∀ g : Ground D M G, S ⊆ M →
      Universal (extensionM g) (rows M) (cols M) (colors M) := by
  obtain ⟨d,reads⟩ := compile_names hs onto
  choose a b h using fun t => reads (target D t)
  let T := support gi (encode K) codeId (target D)
  let L := support (encode ℕ) (encode K) codeId a
  let R := support (encode A) (encode K) codeId b
  let U : Set V := {spanV di (encode K), answers di (encode K) d, queries di d,
    table di (encode K) d, window gi (encode K)}
  have su : U.Countable := ((((Set.countable_singleton _).insert _).insert _).insert _).insert _
  refine ⟨((U ∪ T) ∪ L) ∪ R,((su.union (small_support ..)).union (small_support ..)).union
    (small_support ..),?_⟩
  intro M G g sub
  simp only [Set.union_subset_iff] at sub
  obtain ⟨⟨⟨cu,ct⟩,cl⟩,cr⟩ := sub
  simp only [U,Set.insert_subset_iff,Set.singleton_subset_iff] at cu
  obtain ⟨s,ans,q,r,w⟩ := cu
  obtain ⟨F,hF,mF,vF⟩ := actual_function g s ans q r
  rw [product_axis g] at mF
  refine ⟨F,hF,mF,?_⟩
  intro Z hZ mZ
  have z : MapOn (axis M gi) (axis M (encode K)) Z := by
    rw [product_axis g]
    exact mZ
  have sp : spanV gi (encode K) ∈ M := ct (Or.inl rfl)
  obtain ⟨j,hj,eq⟩ := restrict_guest g sp w hZ
  have c : codeId j ∈ M := hj
  obtain ⟨_,aj,qj,_⟩ := support_mem g ct c
  have actual := interpreted g hj z eq k₀ aj qj
  obtain ⟨U',hu,mu,vu⟩ := realize_family g cl c
  obtain ⟨V',hv,mv,vv⟩ := realize_family g cr c
  exact realizes_equations g (h j) mF mZ vF actual hu hv mu mv vu vv

end
end InvariantsUniversality.FixedMoving.Decoder
