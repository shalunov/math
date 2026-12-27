import ProjectPath824

/-! Project the second real of a genuinely coded relation on the play chart.
The selected branch gives the actual witness, not only nonemptiness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option maxRecDepth 5100
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.Project
universe u
variable {M : Model.{u}}
open Classical
variable {Γ : Type u} {A : Ctx M Γ}
variable {r x y : Real M} {w : N M} {f : Fn M}
variable {P : Real M → Real M → Prop}

def answer (f : Fn M) := tape (rightSeq (leftSeq f))

theorem answerD {t : Γ → Fn M} (v : FnV A t) :
    RV A (fun z => answer (t z)) := (rightD (leftD v)).tape

theorem answer_bit (u : Inside f) {i : N M} (b : Begins w f) (l : i < lo w) :
    bit (answer f) i = bool (hi (lo (look w i))) := by
  rw [b i l]
  exact (right_in (left_in u)).bit_tape _

theorem sound (d : Reads r (fun p => P (tape p.1.val) (tape p.2.val)))
    (u : Inside f) (h : path r x f) : P x (answer f) := by
  obtain ⟨a,b⟩ := (path_iff u).mp h
  obtain ⟨t,c⟩ := (accepts_iff f).mp a
  rw [cert_unique _ d.1 (right_in u) c,witness_pos _ d.1] at t
  have e : tape (leftSeq (leftSeq f)) = x := by
    apply Real.by_bit
    intro i
    rw [(left_in (left_in u)).bit_tape,leftSeq,leftSeq,b,bit_bool]
  rw [← e]
  exact (d.2 (unmix (left_in u))).mpr t

theorem complete (d : Reads r (fun p => P (tape p.1.val) (tape p.2.val)))
    (a : P x y) : ∃ f, Inside f ∧ path r x f ∧ answer f = y := by
  let p : Plays M := (⟨bit x,bitIn x⟩,⟨bit y,bitIn y⟩)
  have e (z : Real M) : tape (bit z) = z :=
    Real.by_bit fun i => ((bitIn z).bit_tape i).trans (bit_bool _ _)
  have v : eval (playBasis M) r (addr p) := by
    apply (d.2 p).mp
    change P (tape (bit x)) (tape (bit y))
    rwa [e,e]
  let g := witness (playBasis M) r (addr p)
  let F := joinTrace p g
  have u : Inside F := joinTrace_in p (witness_in (playBasis M) r (addr p))
  have l : leftSeq F = mixed p := funext fun _ => lo_cp _ _
  have k : rightSeq F = g := funext fun _ => hi_cp _ _
  refine ⟨F,u,(path_iff u).mpr ⟨(accepts_iff F).mpr ?_,?_⟩,?_⟩
  · rw [l,k,decode_mix]
    exact ⟨by unfold g; rw [witness_pos _ d.1]; exact v,certified _ d.1 _⟩
  · intro i
    change leftSeq (leftSeq F) i = _
    rw [l]
    exact lo_cp _ _
  · have q : rightSeq (mixed p) = bit y := funext fun _ => hi_cp _ _
    rw [answer,l,q,e]

theorem witness_iff (d : Reads r (fun p => P (tape p.1.val) (tape p.2.val)))
    (x y : Real M) : P x y ↔ ∃ f, Inside f ∧ path r x f ∧ answer f = y := by
  refine ⟨complete d,?_⟩
  rintro ⟨f,u,h,rfl⟩
  exact sound d u h

theorem projection_iff (d : Reads r (fun p => P (tape p.1.val) (tape p.2.val)))
    (x : Real M) : (∃ y, P x y) ↔ ∃ f, Inside f ∧ path r x f := by
  constructor
  · rintro ⟨y,a⟩
    obtain ⟨f,u,h,_⟩ := complete d a
    exact ⟨f,u,h⟩
  exact fun ⟨f,u,h⟩ => ⟨answer f,sound d u h⟩

theorem root_iff (d : Reads r (fun p => P (tape p.1.val) (tape p.2.val)))
    (x : Real M) : alive r x (nilW M) ↔ ∃ y, P x y :=
  alive_nil.trans (projection_iff d x).symm

theorem borel_projection (dc : DC M)
    (b : (plays M).Borel (fun p => P (tape p.1.val) (tape p.2.val))) :
    ∃ r : Real M, Reads r (fun p => P (tape p.1.val) (tape p.2.val)) ∧
      (∀ x y, P x y ↔ ∃ f, Inside f ∧ path r x f ∧ answer f = y) ∧
      (∀ x, alive r x (nilW M) ↔ ∃ y, P x y) := by
  obtain ⟨q,a,v⟩ := extract (playBasis M) dc b
  have d : Reads q (fun p => P (tape p.1.val) (tape p.2.val)) := ⟨a,v⟩
  exact ⟨q,d,witness_iff d,root_iff d⟩

end IU8111DC.Project
