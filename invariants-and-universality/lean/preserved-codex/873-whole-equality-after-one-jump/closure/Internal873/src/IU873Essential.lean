import IU873Rows
/-! Independent replacement is encoded by splitting one fair tape into the
even array and the odd replacement real. Essential means positive probability
of a changed degree under that replacement (Least-Supports.tex 283–290). -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def evenSlots (M : Model.{u}) : Slots M where
  f := ev
  g n := lo (div2 n)
  hf := graph_exists (by unfold ev;fd)
  hg := (compDiv (fun _ => 0)).left.1
  back j := by rw [div_even,lo_cp]

def oddSlots (M : Model.{u}) : Slots M where
  f n := S (ev n)
  g n := lo (div2 n)
  hf := graph_exists (by unfold ev;fd)
  hg := (compDiv (fun _ => 0)).left.1
  back j := by rw [div_odd,lo_cp]

def arrayTape (t : Real M) := (evenSlots M).sample t
def freshTape (t : Real M) := (oddSlots M).sample t

theorem split_join (a b : Real M) :
    arrayTape (join a b) = a ∧ freshTape (join a b) = b := by
  constructor
  · apply Real.by_bit
    intro i
    rw [arrayTape,Slots.sample_bit]; exact (join_spec _ _ i).1
  · apply Real.by_bit
    intro i
    rw [freshTape,Slots.sample_bit]; exact (join_spec _ _ i).2

theorem join_split (t : Real M) : join (arrayTape t) (freshTape t) = t := by
  apply Real.by_bit
  intro j
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact (join_spec _ _ i).1.trans ((evenSlots M).sample_bit t i)
  · exact (join_spec _ _ i).2.trans ((oddSlots M).sample_bit t i)

def resample (j : N M) (z w : Real M) := (rowSlots j).insertRow w z

theorem resample_same (j : N M) (z w : Real M) : IU881.row M (resample j z w) j = w := by
  rw [row_sample,resample,Slots.sample_insert]

theorem resample_other {i j : N M} (e : j ≠ i) (z w : Real M) :
    IU881.row M (resample j z w) i = IU881.row M z i := by
  apply Real.by_bit
  intro k
  rw [row_sample,row_sample,Slots.sample_bit,Slots.sample_bit,resample,Slots.insert_bit]
  change (if cp j (hi (cp i k)) = cp i k then _ else _) = _
  rw [hi_cp,ite_eq_right (fun p => e (cp_inj p).1)]

theorem resample_coordinate {I : M.obj} (a : M.obj) (j : N M) (z w : Real M)
    {i : N M} (l : M.mem i.v I) :
    read M (vector M I a (resample j z w)) i.v =
      if j = i then degree (join (view M (read M a i.v)) w)
      else read M (vector M I a z) i.v := by
  rw [vector_get _ _ l,vector_get _ _ l,asN_v]
  split
  next e => rw [e,resample_same]
  next e => rw [resample_other e]

def Unchanged (I a H : M.obj) (j : N M) (t : Real M) :=
  output I a H (arrayTape t) = output I a H (resample j (arrayTape t) (freshTape t))

theorem unchangedD (I a H : M.obj) (u : Num A i) (v : RV A x) :
    D A fun t => Unchanged I a H (i t) (x t) := by
  let z := (evenSlots M).sampleV v
  let w := (oddSlots M).sampleV v
  have r : RV A (fun t => resample (i t) (arrayTape (x t)) (freshTape (x t))) := by
    let n := Num.norm (V.last A)
    exact FnV.tape (t:=fun t j => if cp (i t) (hi j) = j then
      bit (freshTape (x t)) (hi j) else bit (arrayTape (x t)) j)
      (Num.cond ((u.up.cp n.hi).eq n) (bitV w.up n.hi) (bitV z.up n))
  exact ((V.const H).rd (vectorV I a z)).eq ((V.const H).rd (vectorV I a r))

def essentials (I a H : M.obj) :=
  IU881.cut M I fun j => ¬Fair M (Unchanged I a H (asN M j))

theorem mem_essentials (I a H : M.obj) (j : N M) :
    M.mem j.v (essentials I a H) ↔ M.mem j.v I ∧ ¬Fair M (Unchanged I a H j) := by
  have d : D (base M) (fun x => ¬ Fair M (Unchanged I a H (asN M x))) := by
    apply D.neg
    apply fairD
    intro Δ B l t p v
    exact unchangedD _ _ _ (Num.norm ((V.root _).pull p)) v
  unfold essentials
  rw [mem_cut _ d,asN_v]

theorem essentials_sub (I a H : M.obj) : M.sub (essentials I a H) I := by
  intro j h
  unfold essentials at h
  rw [mem_cut _ ?_] at h
  · exact h.1
  apply D.neg
  apply fairD
  intro Δ B l t p v
  exact unchangedD _ _ _ (Num.norm ((V.root _).pull p)) v

theorem lists_sub {I a : M.obj} (h : lists M I a) : M.sub I M.omega :=
  h.1.elim (fun t => by rw [t];exact fun _ => id) (fun t => nat_sub ⟨I,t⟩)

theorem essentials_nat {I a : M.obj} (h : lists M I a) (H : M.obj) :
    M.sub (essentials I a H) M.omega :=
  fun _ t => lists_sub h _ (essentials_sub I a H _ t)

end IU873
