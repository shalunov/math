import Selection843
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3800
open IU821FO (stretch stretch_s stretch_zero pow pow_pos Card Level Cyl Hit charge)
open IU842 (G NN Mass mass law sub allY)

def num (i : NN (sameZF M)) : N M := ⟨i.val,i.nat⟩

theorem lift_code {f : Fn M} (u : Inside f) :
    NN.Code (fun i : NN (sameZF M) => idx (f (num i))) := by
  obtain ⟨s,hs⟩ := u
  have edge (i : N M) : G s i.v (f i).v := (edge842 _ _ _).mpr ((hs _).mpr ⟨i,rfl⟩)
  refine ⟨s,⟨?_,?_⟩,fun i => edge (num i)⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (hs z).mp hz
    exact ⟨_,_,i.ok,(f i).ok,(op842 _ _ _).mpr rfl⟩
  intro x hx
  let i : N M := ⟨x,hx⟩
  refine ⟨_,edge i,?_⟩
  intro y hy
  obtain ⟨j,e⟩ := (hs _).mp ((edge842 _ _ _).mp hy)
  have eq : i = j := N.ext (op_inj (M:=M) e).1
  rw [eq]
  exact (op_inj (M:=M) e).2

theorem idxS (i : N M) : idx (S i) = (idx i).next :=
  NN.ext ((sameZF M).uniqueSucc (succ842 _) (idx i).step)
theorem numS (i : NN (sameZF M)) : num i.next = S (num i) :=
  N.ext (congrArg NN.val (idxS (num i)).symm)
theorem idx0 : idx (0 : N M) = 0 := rfl
theorem idx1 : idx (1 : N M) = 1 := idxS 0

theorem idx_add (a b : N M) : idx (plus a b) = idx a + idx b := by
  have d : Inside (fun j => plus a j) := graph_exists (by fd)
  apply NN.Code.ind (lift_code d) ((NN.Code.const (idx a)).add NN.Code.ident) _ _ (idx b)
  · change idx (plus a 0) = idx a + 0
    rw [p0,add_zero]
  intro i ih
  rw [numS,ps,idxS,ih,NN.addNext]

theorem idx_scale (a b : N M) : idx (stretch a b) = idx a * idx (pow b) := by
  have d (c : N M) : Inside (fun j => stretch c j) :=
    graph_exists (IU821FO.stretchD (Num.const _) (Num.norm (V.root _)))
  apply NN.Code.ind (lift_code (d a)) ((NN.Code.const (idx a)).mul (lift_code (d 1))) _ _ (idx b)
  · change idx (stretch a 0) = idx a * idx (stretch 1 0)
    rw [stretch_zero,stretch_zero,idx1,mul_one]
  intro i ih
  rw [numS,stretch_s,stretch_s,idx_add,idx_add,ih,mul_add]

theorem idx_mono {i j : N M} (h : i ≤ j) : idx i ≤ idx j := by
  rcases h with rfl|h
  · exact le_rfl
  · exact (sameZF M).transNat j.ok _ h

theorem pow_large (j : N M) : S j ≤ pow j := by
  unfold IU821FO.pow
  apply D.ind (r:=fun n => S n ≤ stretch 1 n) _ _ _ j
  · exact (Num.norm (V.root M)).s.le (IU821FO.stretchD (Num.const _) (Num.norm (V.root _)))
  · rw [stretch_zero]; exact IU823FO.refl _
  intro i ih
  rw [stretch_s]
  apply Sle.mpr
  exact llt ih (by
    have h := strictR (stretch 1 i) (pow_pos i)
    rw [p0] at h
    exact h)

def fraction (k n : N M) : IU842.Q (sameZF M) := ⟨idx k,idx (pow n),pow_pos n⟩

/-- Uniform distribution on the exact prefix partition, including all
unions indexed by internally listed sets of length-n binary words.
Card P k supplies an internal list object, even for nonstandard k. -/
def Uniform (M : Model.{u}) (m : M.obj) :=
  ∀ (n k : N M) (P : N M → Prop), Card P k → (∀ w, P w → Level n w) →
    ∀ a, sub a (C M) → (∀ t : Real M, M.mem t.v a ↔ P (Cyl t n)) →
      mass (sameZF M) m a = Mass.real (fraction k n)

def Coin (M : Model.{u}) (m : M.obj) :=
  IU842.prob M.empty M.omega (allY (C M)) (C M) m ∧ Uniform M m

theorem hit_budget {E : Real M} (small : IU821FO.Small E) (j n : N M) :
    Mass.real (fraction (charge E j n) n) ≤ (idx j).fee := by
  apply Mass.realLe
  change idx (charge E j n) * (idx j).next ≤ 1 * idx (pow n)
  rw [one_mul,← idxS]
  have h := idx_mono ((IU821FO.small_iff E).mp small j n)
  rw [idx_scale] at h
  exact le_trans (mul_le_mul_of_nonneg_left (idx_mono (pow_large j)) (NN.nonneg _)) h
end IU843FO
