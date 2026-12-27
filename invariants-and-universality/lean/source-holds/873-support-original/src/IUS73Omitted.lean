import IUS73Mix
/-! Omitted variables and the diffuse alternative on each active fibre. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

variable {r : N M}

def hits (I a H : M.obj) (i : N M) (x : Real M) :=
  Below (input a x i) (output I a H x)

theorem hitsD (I a H : M.obj) (n : Num A i) (v : RV A x) :
    D A fun t => hits I a H (i t) (x t) :=
  belowD (joinV (RV.view ((V.const a).rd n.v)) (rowV v n)) (outD _ _ _ v)

theorem hits_stable (I a H : M.obj) (i : N M) : TailStable (hits I a H i) := by
  intro x y h u z e
  obtain ⟨n,t⟩ := sample_same (rowSlots i) h
  have q : degree (input a x i) = degree (input a y i) := by
    unfold IU873.input
    rw [row_sample,row_sample]
    exact joined_equal _ _ _ n t
  exact ((degree_eq _ _).mp q).2.trans (u z (e.trans (output_same _ _ _ h).symm))

theorem omitted (ad : AD M) (h : ImageLaw I a H b) (l : M.mem r.v I)
    (e : ¬ M.mem r.v (essentials I a H)) :
    Fair M (fun x => ¬hits I a H r x) := by
  have v : Fair M (Unchanged I a H r) := by
    apply byContradiction; intro w
    exact e ((mem_essentials I a H r).mpr ⟨l,w⟩)
  apply (zero_one ad (fun z => hitsD I a H (Num.const r) z) (hits_stable _ _ _ _)).resolve_left
  intro q
  let s := rowSlots r
  let F := fun t => hits I a H r (resample r (arrayTape t) (freshTape t))
  have d : Region M F := fun z => hitsD I a H (Num.const r)
    (s.insertV ((oddSlots M).sampleV z) ((evenSlots M).sampleV z))
  obtain ⟨x,p⟩ := fair_nonempty (sections ad
    (P:=fun t => Unchanged I a H r t ∧ F t)
    (fun u => (unchangedD _ _ _ (Num.const r) u).and (d u))
    (fair_both v (resampled_fair r q)))
  obtain ⟨y,w⟩ := (mem_degrees _).mp (output_mem (a:=a) h.1 x)
  obtain ⟨z,⟨t,j⟩,k⟩ := fair_nonempty (fair_both p (lower_null ad y))
  simp only [Unchanged,F,hits,IU873.input,(split_join _ _).1,(split_join _ _).2,resample_same] at t j
  exact k ((join_r _ _).trans (j y (w.symm.trans t)))

theorem omitted_all (ad : AD M) (h : ImageLaw I a H b) :
    Fair M (fun z => ∀ i : N M, M.mem i.v I → hits I a H i z → M.mem i.v (essentials I a H)) := by
  let F := fun (i : N M) z => M.mem i.v I ∧ hits I a H i z ∧ ¬M.mem i.v (essentials I a H)
  have d : ChoiceDef M F := fun i x => (i.v.mem (V.const _)).and
    ((hitsD _ _ _ i x).and (i.v.mem (V.const _)).neg)
  apply (fair_iff _).mpr
  intro k
  apply (thin_sum (k:=k) ad d ?_).sub
  · intro z t
    obtain ⟨i,w⟩ := not_forall.mp t
    exact ⟨i,(not_imp.mp w).1,not_imp.mp (not_imp.mp w).2⟩
  intro i
  by_cases l : M.mem i.v I ∧ ¬M.mem i.v (essentials I a H)
  · exact ((fair_iff _).mp (omitted ad h l.1 l.2) _).sub fun _ t v => v t.2.1
  exact ((fair_iff _).mp (fair_true M) _).sub fun _ t => (l ⟨t.1,t.2.2⟩).elim

end IU873Support
