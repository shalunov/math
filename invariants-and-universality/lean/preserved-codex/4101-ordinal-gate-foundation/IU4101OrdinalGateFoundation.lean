import IU4101LimitSlotBorel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101NumericBorel IU4101CircuitExtension Classical
noncomputable section
namespace IU4101OrdinalGateFoundation
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 18000000
set_option maxRecDepth 10200
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def RankCode (r : N M → M.obj) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {j : Γ → N M}, Num A j → V A (fun t => r (j t))

def RanksIn (U : M.obj) (r : N M → M.obj) (x : M.obj) :=
  ∃ j : N M, M.mem j.v U ∧ r j = x

theorem ranks_in_code (U : M.obj) {r : N M → M.obj} (dr : RankCode r) :
    IU823FO.D (base M) (RanksIn U r) := by
  apply IU823FO.D.exN
  let j := Num.norm (V.last (base M))
  exact (j.v.mem (V.const U)).and ((dr j).eq (V.root M).up)

theorem rank_set_mem (U cap x : M.obj) {r : N M → M.obj} (dr : RankCode r) :
    M.mem x (IU311Internal.cut M cap (RanksIn U r)) ↔ M.mem x cap ∧ RanksIn U r x :=
  IU311Internal.mem_cut cap (ranks_in_code U dr) x

/-- A single original rank-labeled NOR matrix is internally founded
    under lexicographic descent in its model-membership rank and model
    natural phase. The rank need not be below the model omega; gate
    codes need not respect numerical ordering of their rank indices. -/
theorem founded (E cap : M.obj)
    (me : IU4101.Matrix M.omega E)
    (r : N M → M.obj) (p : N M → N M)
    (dr : RankCode r) (dp : MapCode p)
    (bound : ∀ i, M.mem (r i) cap)
    (desc : ∀ i j : N M, IU4102.val E i.v j.v →
      M.mem (r j) (r i) ∨ (r j = r i ∧ p j < p i)) :
    IU4101.Founded M.omega E := by
  intro U sub nonempty
  obtain ⟨x,xU⟩ : ∃ x, M.mem x U := by
    apply Classical.byContradiction
    intro h
    exact nonempty (fun y hy => h ⟨y,hy⟩)
  let i : N M := ⟨x,sub x xU⟩
  let B := IU311Internal.cut M cap (RanksIn U r)
  have iB : M.mem (r i) B := (rank_set_mem U cap (r i) dr).mpr ⟨bound i,i,xU,rfl⟩
  have ne : B ≠ M.empty := fun h => M.empty_spec _ (h ▸ iB)
  obtain ⟨a,aB,min⟩ := M.foundation B ne
  obtain ⟨_,k,ku,kr⟩ := (rank_set_mem U cap a dr).mp aB
  let T (n : N M) := ∃ j : N M, M.mem j.v U ∧ r j = a ∧ p j = n
  have tc : IU823FO.D (base M) (fun x => T (asN M x)) := by
    apply IU823FO.D.exN
    let j := Num.norm (V.last (base M))
    exact (j.v.mem (V.const U)).and (((dr j).eq (V.const a)).and
      ((dp j).eq (Num.norm (V.root M).up)))
  obtain ⟨q,qm⟩ := TraceP.least_exists tc ⟨p k,k,ku,kr,rfl⟩
  obtain ⟨m,mu,mr,mq⟩ := qm.1
  refine ⟨m.v,mu,fun y my yu => ?_⟩
  let j : N M := ⟨y,(IU4101.matrixType me my).2⟩
  rcases desc m j my with h|⟨eq,h⟩
  · apply min (r j) (mr ▸ h)
    exact (rank_set_mem U cap (r j) dr).mpr ⟨bound j,j,yu,rfl⟩
  · exact qm.2 (p j) (mq ▸ h) ⟨j,yu,eq.trans mr,rfl⟩

end IU4101OrdinalGateFoundation
