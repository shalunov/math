import IU873BaseCount
/-! The parameter of each actual essential row of this single output
is below b. This consequence uses its row event, the given image law,
and the preceding finite parameter votes. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

open IU873.Machine (padded paddedD padded_complete win_check least_check true_win win_right Win jump)

variable {I a H : M.obj} {b : Real M}

theorem parameter_match (ad : AD M) (h : ImageLaw I a H b) (e : CoveredRows I a H) :
    Matched (essentials I a H) a b := by
  intro j t
  let r := param a j
  let B := IU881.cut M (degrees M) (Below r)
  have m (d) : M.mem d B ↔ M.mem d (degrees M) ∧ Below r d :=
    mem_cut _ (belowD (RV.const _) (V.root _)) _
  have inputFull : Fair M (fun z => M.mem (output I a H z) B) := by
    apply fair_mono e
    intro z u
    exact (m _).mpr ⟨output_mem h.1 _,fun y v => (join_l _ _).trans (u j t y v)⟩
  have targetFull := (((image_iff _ _ _ _).mp h).2 B
    (fun _ u => ((m _).mp u).1)).mp inputFull
  let F := fun p s => ∀ i, padded (join b s) p i = bit r i
  have d : ChoiceDef M F := by
    intro Δ A p x u v
    apply D.allN
    let i := Num.norm (V.last A)
    exact (paddedD (joinV (RV.const _) v.up) u.up i).eq (bitD (RV.const _) i)
  have pos : Positive fun z => ∃ p, F p z := by
    intro q
    obtain ⟨_,v,w⟩ := fair_nonempty (fair_both targetFull q)
    exact w (padded_complete (((m _).mp v).2 _ rfl))
  obtain ⟨p,k⟩ := positive_index ad d pos
  obtain ⟨W,_,u,x⟩ := positive_closed ad (P:=F p) (fun v => d (Num.const _) v) k
  obtain ⟨n,z,f,g⟩ := dense_cylinder u (S 1)
  obtain ⟨v,w⟩ := least_check (P:=Win b p (Cyl z n)) (win_check _ _ _) (true_win f g x)
  exact v.left.cong fun i => win_right f g x i _ (w i).1

theorem joint_identification (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (f : SupportFacts I a H) (l : Listing M (essentials I a H)) :
    (∀ z, degree (l.joint a b z) = degree (join b (l.packed z))) ∧
    (∀ P, Fair M (fun z => P (l.packed z)) ↔ Fair M P) ∧
    Fair M (fun z => LowOver b (l.joint a b z) ∧
      ∀ y, degree y = output I a H z → LowOver b y ∧ Three (l.joint a b z) y) := by
  have u := support_rows ad f
  have t := parameter_match ad h u
  have n := essentials_nat d H
  obtain ⟨_,v⟩ := l.restrict_support h f.2.1
  have low := simultaneous_low ad d h l t
  have lower := (l.lower_criterion n h).mpr u
  have upper := upper_bound ad d h l u v
  refine ⟨l.joint_packed n t,l.packed_fair n,fair_mono (fair_both low (fair_both lower upper)) ?_⟩
  intro z e
  refine ⟨e.1.1,fun y q => ?_⟩
  have r := e.1.2 y q
  have c := e.2.1 y q
  have a := e.2.2 y q
  exact ⟨r,c,a,sandwich r (join_l _ _) c a⟩

theorem internal_event_of_support (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (f : SupportFacts I a H) :
    FiniteNonempty (M:=M) (essentials I a H) ∧ M.mem (fullEvent I a H b) (coins M I a) := by
  have s := support_size ad h f
  obtain ⟨l⟩ := (listing_iff _).mp s
  refine ⟨s,(event_fair _ _ _ _).mpr ?_⟩
  exact fair_mono (joint_identification ad d h f l).2.2
    fun z t => (success_iff d h l z).mpr fun y e => (t.2 y e).2

end IU873
