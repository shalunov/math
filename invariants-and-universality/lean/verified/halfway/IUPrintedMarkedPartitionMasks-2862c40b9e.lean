import IUPrintedMarkedPartitionCore

open Set Function MeasureTheory MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.MarkedTable
noncomputable section
variable {Z B K Ω : Type*} [MeasurableSpace Z] [MeasurableSpace B]
variable (V : PartitionCodeOps Z B) (Co : Z×B→B)

def partitionMaskRaw (yes no : K) (z : Z) (b : B) (k : K) : B :=
  if yes=no then (if k=yes then V.one else V.zero)
  else if k=yes then b else if k=no then Co (z,b) else V.zero

theorem partitionMaskRaw_measurable [Countable K] (mCo : Measurable Co) (yes no : K) :
    Measurable (fun q : Z×B=>partitionMaskRaw V Co yes no q.1 q.2) := by
  refine measurable_pi_iff.2 fun k=>?_
  by_cases h : yes=no
  · by_cases hy : k=yes
    · simpa only [partitionMaskRaw,h,ite_true,hy] using (measurable_const (a:=V.one) : Measurable (fun _ : Z×B=>V.one))
    · have hny : k≠no := fun q=>hy (q.trans h.symm)
      simpa only [partitionMaskRaw,h,ite_true,hny,ite_false] using (measurable_const (a:=V.zero) : Measurable (fun _ : Z×B=>V.zero))
  · by_cases hy : k=yes
    · simpa only [partitionMaskRaw,h,ite_false,hy,ite_true] using (measurable_snd : Measurable (Prod.snd : Z×B→B))
    · by_cases hn : k=no
      · have hny : no≠yes := fun q=>h q.symm
        simpa only [partitionMaskRaw,h,ite_false,hn,hny,ite_true] using mCo
      · simpa only [partitionMaskRaw,h,ite_false,hy,hn] using (measurable_const (a:=V.zero) : Measurable (fun _ : Z×B=>V.zero))

variable (R : PartitionCodeSemantics (Ω:=Ω) V)
variable (readCo : ∀ z b,R.read z (Co (z,b))=(R.read z b)ᶜ)

include readCo in
theorem partitionMaskRaw_fiber (yes no : K) (z : Z) (b : B) (k : K) :
    R.read z (partitionMaskRaw V Co yes no z b k) =
      {x | (if x∈R.read z b then yes else no)=k} := by
  ext x
  by_cases hh : yes=no
  · subst no
    by_cases hk : k=yes
    · simp [partitionMaskRaw,hk,R.read_one]
    · simp [partitionMaskRaw,hk,Ne.symm hk,R.read_zero]
  · by_cases hk : k=yes
    · subst k
      by_cases hp : x∈R.read z b
      · simp [partitionMaskRaw,hh,hp]
      · simp [partitionMaskRaw,hh,hp,Ne.symm hh]
    · by_cases hn : k=no
      · subst k
        by_cases hp : x∈R.read z b
        · simp [partitionMaskRaw,hh,hk,hp,readCo]
        · simp [partitionMaskRaw,hh,hk,hp,readCo]
      · by_cases hp : x∈R.read z b
        · simp [partitionMaskRaw,hh,hk,hn,hp,Ne.symm hk,R.read_zero]
        · simp [partitionMaskRaw,hh,hk,hn,hp,Ne.symm hn,R.read_zero]

variable [Countable K] [MeasurableEq B]
include readCo in
def partitionMask (e : ℕ→K) (he : Surjective e) (yes no : K) (z : Z) (b : B) :
    PartitionArrays V e z := by
  let f (x : Ω) := if x∈R.read z b then yes else no
  have hf : (Set.range f).Finite := (Set.toFinite ({yes,no} : Set K)).subset (by
    rintro _ ⟨x,rfl⟩
    by_cases hx : x∈R.read z b <;> simp [f,hx])
  exact ⟨partitionMaskRaw V Co yes no z b,
    partition_valid_of_read_fibers V R e he z _ f hf (partitionMaskRaw_fiber V Co R readCo yes no z b)⟩

theorem partitionMask_measurable (mCo : Measurable Co) (e : ℕ→K) (he : Surjective e)
    (yes no : K) (z : Z) :
    Measurable (partitionMask V Co R readCo e he yes no z) :=
  ((partitionMaskRaw_measurable (K:=K) V Co mCo yes no).comp
    (measurable_const.prodMk measurable_id)).subtype_mk

theorem partitionMask_read (e : ℕ→K) (he : Surjective e) (yes no : K) (z : Z) (b : B) (x : Ω) :
    partitionRead V R e z (partitionMask V Co R readCo e he yes no z b) x =
      (if x∈R.read z b then yes else no) := by
  apply (partitionRead_iff V R e z _ x _).1
  change x∈R.read z (partitionMaskRaw V Co yes no z b _)
  rw [partitionMaskRaw_fiber V Co R readCo]
  exact rfl

#print axioms partitionMaskRaw_measurable
#print axioms partitionMask_measurable
#print axioms partitionMask_read
end
end InvariantsUniversality.MarkedTable
