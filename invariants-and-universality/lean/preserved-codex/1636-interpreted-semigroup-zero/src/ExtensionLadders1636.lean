import ExtensionClubs1636

/-! The same ground matrix defines one internal graph on Λ × ν.
Both coordinates may vary, including the choice of row. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 DeltaCount Order
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {p : A}
    {κ μ : Cardinal.{0}}

abbrev key (i : Stage κ × Stage μ) : Name A := pair (tag i.1) (tag i.2)
theorem key_listing : Listing (prodName (oname κ.ord) (oname μ.ord) : Name A) (key (κ := κ) (μ := μ)) := by
  constructor
  · intro x
    rw [oname,oname,check_ordPreset,check_ordPreset]
    simp only [prodName,mem,idx,item,weight,top_inf_eq,key,tag]
  · intro i j ne
    rw [key,key,canonicalPair_beq_eq,← le_bot_iff]
    by_cases h : i.1 = j.1
    · exact inf_le_right.trans ((ordinal_list _).apart i.2 j.2 (fun e => ne (Prod.ext h e))).le
    · exact inf_le_left.trans ((ordinal_list _).apart i.1 j.1 h).le

abbrev place (L : Hosts.Ladder) (i : Stage lam × Stage nu) : Name A :=
  tag (L.ladder i.1 i.2)
def matrix (L : Hosts.Ladder) : Name A := zipName key (place L)
def Entry {U : Ultra A} (G i j a : Obj U) := Edge G (opair i j) a
def atB (g i j a : Name A) := mem (pair (pair i j) a) g

theorem entry_iff (g i j a : Name A) :
    Entry (obj U g) (obj U i) (obj U j) (obj U a) ↔ U.holds (atB g i j a) := by
  rw [Entry,opair_at,edge_obj];rfl

theorem matrix_arr (L : Hosts.Ladder) :
    Arr (obj U (matrix L)) (product (card U lam) (card U nu)) (card U lam) := by
  rw [card,card,ordinal,ordinal,prod_obj]
  exact zip_arr U key_listing (s := place L) (fun i => tag_mem _)

theorem matrix_limit (L : Hosts.Ladder) (i j a : Name A) :
    atB (matrix L) i j a ≤ limitB a := by
  refine zip_reduce (r := key) (s := place L) le_rfl fun t _ _ _ ha =>
    limit_stable.move (revN ha) (tag_limit (z := L.ladder t.1 t.2) (L.limit _ _))

theorem matrix_increasing (L : Hosts.Ladder) {i j k a b : Name A}
    (h : p ≤ atB (matrix L) i j a) (g : p ≤ atB (matrix L) i k b)
    (hlt : p ≤ mem j k) : p ≤ mem a b := by
  refine zip_reduce h fun u _ hu h1 ha => zip_reduce (hu.trans g) fun v _ hv h2 hb => ?_
  rw [key,canonicalPair_beq_eq] at h1 h2
  by_cases he : u.1 = v.1
  · have q := member (hv.trans (h1.trans inf_le_right))
      (member' (h2.trans inf_le_right) (hv.trans (hu.trans hlt)))
    by_cases hl : u.2 < v.2
    · refine member (revN (hv.trans ha)) (member' (revN hb) (tag_in ?_))
      rw [he];exact L.mono _ hl
    · exact q.trans ((tag_out hl).trans bot_le)
  · exact (transN (revN (hv.trans (h1.trans inf_le_left))) (h2.trans inf_le_left)).trans
      (((ordinal_list _).apart u.1 v.1 he).le.trans bot_le)

def LadderMatrix {U : Ultra A} (G X Y : Obj U) :=
  Arr G (product X Y) X ∧ (∀ i j a, Entry G i j a → Limit a) ∧
    ∀ i j k a b, Entry G i j a → Entry G i k b → j ∈ k → a ∈ b

theorem ladder_matrix (L : Hosts.Ladder) :
    LadderMatrix (obj U (matrix L)) (card U lam) (card U nu) := by
  refine ⟨matrix_arr U L,?_,?_⟩
  · intro i j a h
    obtain ⟨x,rfl⟩ := onto U i
    obtain ⟨y,rfl⟩ := onto U j
    obtain ⟨z,rfl⟩ := onto U a
    exact (limit_iff U _).mpr (U.up (matrix_limit L x y z) ((entry_iff U ..).mp h))
  · intro i j k a b h g l
    obtain ⟨x,rfl⟩ := onto U i
    obtain ⟨y,rfl⟩ := onto U j
    obtain ⟨z,rfl⟩ := onto U k
    obtain ⟨v,rfl⟩ := onto U a
    obtain ⟨w,rfl⟩ := onto U b
    exact U.up (matrix_increasing L (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right)
      (U.meet (U.meet ((entry_iff U ..).mp h) ((entry_iff U ..).mp g)) ((mem_obj U).mp l))
end IU.Model1636.Extension
