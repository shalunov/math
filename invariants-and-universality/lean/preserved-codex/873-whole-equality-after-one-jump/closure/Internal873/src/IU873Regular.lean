import IU873Lift
/-! Inner approximation on definable positive events. In this file
'positive' means failure of arbitrarily small internal open covers.
The flag selector gives a coded Boolean test outside the actual exceptional
bank. One positive G-delta piece then has a positive closed subset. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def Positive (P : Real M → Prop) := ¬ Fair M (fun a => ¬ P a)

theorem positive_iff (P : Real M → Prop) :
    Positive P ↔ ∃ k, ¬ Thin P k := by
  unfold Positive
  rw [fair_iff]
  simp only [not_not,not_forall]

theorem positive_index {F : N M → Real M → Prop} (ad : AD M) (d : ChoiceDef M F)
    (p : Positive (fun a => ∃ j, F j a)) : ∃ j, Positive (F j) := by
  obtain ⟨k,h⟩ := (positive_iff _).mp p
  apply byContradiction
  intro t
  apply h
  apply thin_sum ad d
  intro i
  exact not_not.mp fun v => t ⟨i,(positive_iff _).mpr ⟨_,v⟩⟩

theorem closed_intersection (ad : AD M) {F : N M → Real M → Prop}
    (d : ChoiceDef M F) (o : ∀ i, Overt (F i))
    (p : Positive fun a => ∀ i, F i a) :
    ∃ W k, Large W k ∧ ∀ a, ¬OpenAt W 0 a → ∀ i, F i a := by
  let L := fun i U => ∀ a, OpenAt U 0 a ↔ F i a
  have e : ChoiceDef M L := by
    intro Δ A i x h v
    apply IU881.allR
    let a := RV.view (V.last A)
    exact (openD v.up (Num.const _) a).iff (d h.up a)
  obtain ⟨G,g⟩ := real_choice ad e (fun i => solo_open
    (P:=F i) (fun t => d (Num.const _) t) (o _))
  have r : Residual M G = fun a => ∀ i, F i a :=
    funext fun a => propext (forall_congr' fun i => g i a)
  obtain ⟨k,h⟩ := (positive_iff _).mp p
  rw [← r] at h
  obtain ⟨W,v,t⟩ := closed_inside ad h
  rw [r] at t
  exact ⟨W,_,v,t⟩

variable {P : Real M → Prop}

theorem flag (d : Region M P) : ∃ R : M.obj, Typed M R ∧ Total M R ∧
    ∀ a y, Rel R a y → (bit y 0 = 1 ↔ P a) := by
  let Q := fun z => ∃ a y : Real M, z = M.ordered a.v y.v ∧ (bit y 0 = 1 ↔ P a)
  have e : D (base M) Q := by
    apply D.exR;apply D.exR
    let a := (RV.view (V.last (base M))).up
    let y := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (a.v.ord y.v)).and
      (((bitD y (Num.const 0)).eq (Num.const 1)).iff (d a))
  obtain ⟨R,h⟩ := sep (M.power (M.power (M.power M.omega))) e
  refine ⟨R,fun _ v => ?_,fun a => ?_,fun a y t => ?_⟩
  · obtain ⟨a,y,l,_⟩ := ((h _).mp v).2
    exact ⟨a,y,l⟩
  · let f := fun (_ : N M) => if P a then (1 : N M) else 0
    have u : Inside f := graph_exists (Num.const _)
    let y := tape f
    refine ⟨y,(h _).mpr ⟨pair_bound ((M.power_spec _ _).mpr a.sub)
      ((M.power_spec _ _).mpr y.sub),a,y,rfl,?_⟩⟩
    unfold y
    rw [u.bit_tape]
    by_cases p : P a <;> simp [f,p,Ne.symm nz]
  · obtain ⟨b,z,e,l⟩ := ((h _).mp t).2
    obtain ⟨r,s⟩ := op_inj (M:=M) e
    rwa [Real.ext r,Real.ext s]

def bankPiece (E C : Real M) (m j : N M) (a : Real M) :=
  ∀ i, OpenAt C (cp 0 (cp j i)) a ∧ ¬stage E m i a

theorem bankPieceD (E C : Real M) (m : N M) : ChoiceDef M (bankPiece E C m) := by
  intro Δ A i y v h
  apply D.allN
  let t := Num.norm (V.last A)
  exact (openD (RV.const C) ((Num.const 0).cp (v.up.cp t)) h.up).and
    (stageD (RV.const E) (Num.const m) t h.up).neg

theorem positive_closed (ad : AD M) (d : Region M P) (p : Positive P) :
    ∃ W k, Large W k ∧ ∀ a, ¬OpenAt W 0 a → P a := by
  obtain ⟨k,b⟩ := (positive_iff _).mp p
  obtain ⟨R,r,t,f⟩ := flag d
  obtain ⟨G,C,E,g,u,v⟩ := printed_local_selection_measure_821 M ad R r t
  let m := S k
  have e (a) (w : ¬OpenAt E m a) : P a ↔ ∃ j, ∀ i, OpenAt C (cp 0 (cp j i)) a := by
    obtain ⟨y,l⟩ := g.2.1 a
    exact (f a y (v a y (fun s => w (s m)) l)).symm.trans (((read_rel g.1).mp l) 0)
  have pos : Positive (fun a => ∃ j, bankPiece E C m j a) := by
    refine (positive_iff _).mpr ⟨m,fun z => b ?_⟩
    have a : Thin (OpenAt E m) m := ⟨E,u m,fun _ => id⟩
    apply (a.either z).sub
    intro x h
    by_cases w : OpenAt E m x
    · exact .inl w
    obtain ⟨j,l⟩ := (e x w).mp h
    exact .inr ⟨j,fun i => ⟨l i,fun q => w (stage_open _ q)⟩⟩
  obtain ⟨j,q⟩ := positive_index ad (bankPieceD E C m) pos
  let F := fun i a => OpenAt C (cp 0 (cp j i)) a ∧ ¬ stage E m i a
  have z : ChoiceDef M F := fun i a =>
    (openD (RV.const C) ((Num.const 0).cp ((Num.const j).cp i)) a).and
      (stageD (RV.const E) (Num.const m) i a).neg
  obtain ⟨W,l,h,w⟩ := closed_intersection ad z
    (fun _ => (openO _ _).both (stageL _ _ _).neg.overt) q
  refine ⟨W,l,h,fun a o => ?_⟩
  have x := w a o
  have no : ¬ OpenAt E m a := fun t =>
    let ⟨i,q⟩ := (covered E a m).mp t
    (x i).2 q
  exact (e a no).mpr ⟨j,fun i => (x i).1⟩

end IU873
