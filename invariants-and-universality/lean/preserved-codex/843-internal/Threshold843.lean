import Events843
import ICLimsup
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open IU842 (G NN Mass mass fn law sub allY)

def idx (n : N M) : NN (sameZF M) := ⟨n.v,n.ok⟩

/-- Compares the cut at b with a telescoping budget. -/
def Pay (M : Model.{u}) (m i b : M.obj) :=
  ∃ j u v x r, IU842.succ i j ∧ IU842.feeCode M.empty M.omega i u ∧
    IU842.feeCode M.empty M.omega j v ∧ G m b x ∧ IU842.plus M.empty M.omega v x r ∧ sub r u

theorem pay_def (M : Model.{u}) (m : M.obj) : IU842.D₂ (Pay M m) := by
  have : Nonempty M.obj := ⟨M.empty⟩
  unfold Pay IU842.feeCode
  fm

theorem pay_iff {X m b : M.obj} (lm : law M.empty M.omega (allY X) m) (bx : sub b X)
    (i : N M) : Pay M m i.v b ↔
      (idx i).next.fee + mass (sameZF M) m b ≤ (idx i).fee := by
  let h := sameZF M
  constructor
  · rintro ⟨j,u,v,x,r,sj,hu,hv,bx',hp,le⟩
    rw [h.uniqueSucc sj (idx i).step] at hv
    rw [(h.feeIff (idx i)).mp hu,(show r = ((idx i).next.fee + mass h m b).val by
      rw [(h.feeIff (idx i).next).mp hv,← h.valMass lm bx'] at hp
      exact h.plusUnique hp (Mass.sum _ _))] at le
    exact le
  · intro a
    exact ⟨_,_,_,_,_,(idx i).step,(h.feeIff (idx i)).mpr rfl,(h.feeIff (idx i).next).mpr rfl,
      h.atMass lm bx,Mass.sum _ _,a⟩

def Accept (M : Model.{u}) (X m T : M.obj) (n k : N M) :=
  ∃ b, failure M X T n k b ∧ Pay M m n.v b

theorem acceptD (X m T : M.obj) {Γ : Type u} {A : Ctx M Γ} {i k : Γ → N M}
    (di : Num A i) (dk : Num A k) : D A (fun a => Accept M X m T (i a) (k a)) := by
  unfold Accept
  apply D.ex
  exact (failureD X T di.up dk.up (V.last _)).and
    (def842 (pay_def M m) di.up.v (V.last _))

theorem accept_exists {X m : M.obj} (lm : law M.empty M.omega (allY X) m)
    (T : M.obj) (n : N M) : ∃ k, Accept M X m T n k := by
  let h := sameZF M
  obtain ⟨f,hf,df,cap,shr⟩ := failure_series X T n
  obtain ⟨p,pos,le⟩ := Mass.gap (NN.feeLt (idx n).nextGt)
  have e : ∃ k : N M, ∃ b, G f k.v b ∧ mass h m b < Mass.real p := by
    by_contra no
    have u : Mass.real p ≤ (0 : Mass h) := by
      apply h.continuityAbove (h.fullField X) lm hf cap shr lm.2.1 (Mass.real p).ok
      intro i b v ib bv
      rw [← h.valMass lm bv]
      exact le_of_not_gt fun bad => no ⟨⟨i,(hf.typed ib).1⟩,b,ib,bad⟩
    exact (Mass.realLt pos).not_ge (by rw [Mass.realZero]; exact u)
  obtain ⟨k,b,ib,lt⟩ := e
  exact ⟨k,b,df k b ib,(pay_iff lm (hf.typed ib).2 n).mpr
    ((add_le_add le_rfl lt.le).trans le)⟩

def thresholds (M : Model.{u}) (X m T : M.obj) : Fn M :=
  fun n => first (Accept M X m T n)

theorem thresholds_internal (X m T : M.obj) : Inside (thresholds M X m T) := by
  apply graph_exists
  unfold thresholds first
  apply Num.pick
  apply D.and
  · apply acceptD <;> fd
  apply D.allN
  apply D.imp
  · fd
  apply D.neg
  apply acceptD <;> fd

theorem least_threshold {X m : M.obj} (lm : law M.empty M.omega (allY X) m)
    (T : M.obj) (n : N M) :
    Accept M X m T n (thresholds M X m T n) ∧
    ∀ j, j < thresholds M X m T n → ¬ Accept M X m T n j :=
  first_spec (P:=Accept M X m T n) (acceptD X m T (Num.const n) (Num.norm (V.root M)))
    (accept_exists lm T n)

end IU843FO
