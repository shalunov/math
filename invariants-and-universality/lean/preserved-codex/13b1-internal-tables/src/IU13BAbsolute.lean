import IU13BTableSets

/-! Absolute lookup through the actual check-name embedding. Extends is
also evaluated on new triples whose codes belong to the extension. -/
noncomputable section
namespace IU13B.Arith
open IUActualGroundForcing IU13B.First.Ground ZFSet
variable {s : Ground} {X : Type 1} {Γ : Env s X}

open IU13B.Tables IU13B.Internal

variable {M : Z} (P : InternalForcing M) {G : Set P.Conditions}

/-- We can use the original preorder as a witness to transitivity in
the larger set. This does not identify it with a freshly computed poset. -/
def up (B : ModelsGround M) (hg : Generic P G) : InternalForcing (extension P G) where
  down := extension_transitive P G
  carrier := P.carrier
  orderCode := P.orderCode
  carrier_mem := ground_subset_extension P (B.checkFragment P) hg P.carrier_mem
  order_mem := ground_subset_extension P (B.checkFragment P) hg P.order_mem
  order_sub := P.order_sub
  refl := P.refl
  trans := P.trans

theorem lengths_iff (t : Stem) (z : Z) :
    pair z (idOf t) ∈ lengths ↔ z = width t.len := by
  constructor
  · intro h
    obtain ⟨u,k⟩ := mem_range.mp h
    obtain ⟨l,d⟩ := pair_inj.mp k
    obtain rfl := id_inj d
    exact l.symm
  · rintro rfl
    exact mem_range.mpr ⟨t,rfl⟩

def Readback (P : InternalForcing M) (G : Set P.Conditions) (z : Z) :=
  z ∈ M ∧ checkName P z ∈ M ∧ HereditaryName P (checkName P z) ∧
  val P G (checkName P z) = z ∧ z ∈ extension P G

theorem readback (B : ModelsGround M) (hg : Generic P G) {z : Z} (h : z ∈ M) :
    Readback P G z :=
  ⟨h,checkName_mem P (B.checkFragment P) h,hereditary_checkName P _,
    val_checkName P G hg.nonempty _,ground_subset_extension P (B.checkFragment P) hg h⟩

variable (U : SequenceFragment M) (B : ModelsGround M)
  (sep : Separates M) (rep : Replaces M)
include U B sep rep

theorem absolute (hg : Generic P G) :
    Readback P G omegaSet ∧ Readback P G lengths ∧ Readback P G prefixes ∧ Readback P G grid ∧
    (∀ i, Readback P G (digit i)) ∧
    (∀ (t : Stem) (z : Z), pair z (idOf t) ∈ val P G (checkName P lengths) ↔
      z = width t.len) ∧
    (∀ t u, pair (idOf t) (idOf u) ∈ val P G (checkName P prefixes) ↔ More t u) ∧
    (∀ t u x y,
      (Yes (extension P G) (val P G (checkName P grid)) (idOf t) (idOf u)
        (tape x) (tape y) ↔ Yes M grid (idOf t) (idOf u) (tape x) (tape y)) ∧
      (Yes M grid (idOf t) (idOf u) (tape x) (tape y) ↔ Fits t u x y)) ∧
    (∀ p q : R, code number p ∈ extension P G → code number q ∈ extension P G →
      (Extends (extension P G) (val P G (checkName P prefixes))
        (val P G (checkName P grid)) (code number p) (code number q) ↔ p.Ext q)) ∧
    (∀ p q : R, code number p ∈ M → code number q ∈ M →
      (Extends M prefixes grid (code number p) (code number q) ↔
        Extends (extension P G) prefixes grid (code number p) (code number q))) := by
  let s : Ground := ⟨M,P,B,U⟩
  obtain ⟨a,b,c⟩ := all_tables s sep rep
  have incl := ground_subset_extension P (B.checkFragment P) hg
  let Q := up P B hg
  have m : grid ∈ extension P G := incl c
  simp only [val_checkName P G hg.nonempty]
  refine ⟨readback P B hg U.omega_mem,readback P B hg a,readback P B hg b,
    readback P B hg c,fun i => readback P B hg (s.nat i),lengths_iff,prefixes_iff,
    fun t u x y => ?_,fun _ _ h k => extends_iff Q m h k,fun _ _ h k => ?_⟩
  · have old := grid_iff P c t u x y
    exact ⟨(grid_iff Q m t u x y).trans old.symm,old⟩
  · exact (extends_iff P c h k).trans (extends_iff Q m (incl h) (incl k)).symm

end IU13B.Arith
