import IU873Statement
/-! Exact remaining obligations. The proof of jump equality uses no
additional measure hypothesis, representative hypothesis or GL₁ premise. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

open IU873.Machine (jump)

def CoveredRows (I a H : M.obj) :=
  Fair M fun z => Incidence (essentials I a H) a z (output I a H z)

def Upper {I a H : M.obj} (l : Listing M (essentials I a H)) (b : Real M) :=
  Fair M fun z => ∀ y, degree y = output I a H z → TLe y (jump (l.joint a b z))

theorem event_iff {I a H : M.obj} {b : Real M} (ad : AD M) (d : lists M I a)
    (h : ImageLaw I a H b) (l : Listing M (essentials I a H)) :
    M.mem (fullEvent I a H b) (coins M I a) ↔ CoveredRows I a H ∧ Upper l b := by
  rw [event_fair]
  have c := l.lower_criterion (essentials_nat d H) h
  constructor
  · intro r
    exact ⟨c.mp (fair_mono r (fun z t y e => ((success_iff d h l z).mp t y e).1)),
      fair_mono r (fun z t y e => ((success_iff d h l z).mp t y e).2.1)⟩
  rintro ⟨t,r⟩
  apply fair_mono (fair_both (output_low ad h) (fair_both (c.mpr t) r))
  intro z q
  apply (success_iff d h l z).mpr
  intro y e
  have a := q.2.1 y e
  have v := q.2.2 y e
  exact ⟨a,v,sandwich (q.1 y e) (join_l _ _) a v⟩

def Remaining (M : Model.{u}) :=
  AD M → ∀ I a, lists M I a → ∀ H b, ImageLaw I a H b →
    ∃ l : Listing M (essentials I a H), CoveredRows I a H ∧ Upper l b

theorem exact_reduction (M : Model.{u}) : Printed M ↔ Remaining M := by
  constructor
  · intro p ad I a d H b h
    obtain ⟨e,t⟩ := p ad I a d H b h
    obtain ⟨l⟩ := (listing_iff _).mp e
    exact ⟨l,(event_iff ad d h l).mp t⟩
  intro p ad I a d H b h
  obtain ⟨l,t⟩ := p ad I a d H b h
  exact ⟨(listing_iff _).mpr ⟨l⟩,(event_iff ad d h l).mpr t⟩

/-- The packed law and the actual H image put both low identities
on one full event using this exact listing and this exact output. -/
theorem simultaneous_low {I a H : M.obj} {b : Real M} (ad : AD M) (d : lists M I a)
    (h : ImageLaw I a H b) (l : Listing M (essentials I a H))
    (p : Matched (essentials I a H) a b) :
    Fair M fun z => LowOver b (l.joint a b z) ∧
      ∀ y, degree y = output I a H z → LowOver b y :=
  fair_both (joint_low ad l (essentials_nat d H) p) (output_low ad h)

end IU873
