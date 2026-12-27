import IU1077BankSurvivors
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Colours remain distinct even when both steps have the same endpoints. -/
inductive Hue
  | raw
  | bank

def RawStep (i j : D.Occ) := D.port j = mate (D.port i)

def Stroke : Hue → D.Occ → D.Occ → Prop
  | .raw => D.RawStep
  | .bank => D.BankStep

theorem raw_total (i : D.Occ) : ∃! j, D.RawStep i j := by
  obtain ⟨j,hj⟩ := List.get_of_mem (D.sewn.closed (D.port i) (D.ports.get_mem i))
  exact ⟨j,hj,fun k hk => D.port_injective (hk.trans hj.symm)⟩

theorem raw_noncrossing (i j k l : D.Occ) (ij : i < j) (jk : j < k) (kl : k < l) :
    ¬ (D.RawStep i k ∧ D.RawStep j l) :=
  D.ports_noncrossing i j k l ij jk kl

variable {D} {i j k l : D.Occ} {c : Hue}

theorem RawStep.symm (e : D.RawStep i j) : D.RawStep j i := by
  unfold RawStep at *
  rw [e,mate_mate]

theorem RawStep.unique (e : D.RawStep i j) (d : D.RawStep i k) : j = k :=
  (D.raw_total i).unique e d

theorem RawStep.ne (e : D.RawStep i j) : i ≠ j := by
  rintro rfl
  exact mate_ne (D.port i) (Eq.symm e)

theorem RawStep.reverses (e : D.RawStep i j) : D.reading j = D.reverseArrow (D.reading i) :=
  congrArg D.arrow e

theorem Stroke.symm (e : D.Stroke c i j) : D.Stroke c j i := by
  cases c with
  | raw => exact RawStep.symm e
  | bank => exact BankStep.symm e

theorem Stroke.unique (e : D.Stroke c i j) (d : D.Stroke c i k) : j = k := by
  cases c with
  | raw => exact RawStep.unique e d
  | bank => exact BankStep.unique e d

theorem Stroke.reverses (e : D.Stroke c i j) : D.reading j = D.reverseArrow (D.reading i) := by
  cases c with
  | raw => exact RawStep.reverses e
  | bank => exact BankStep.reverses e

variable (D)
theorem bank_degree (i : D.Occ) : (∃! j, D.Stroke .bank i j) ↔ D.StemOcc i := by
  rw [← D.bank_domain i]
  constructor
  · rintro ⟨j,h,_⟩
    exact ⟨j,h⟩
  rintro ⟨j,h⟩
  exact ⟨j,h,fun _ e => BankStep.unique e h⟩

theorem survivor_degree (a : D.Address) (i : D.Occ) (c : Hue) :
    D.Stroke c (D.site a) i ↔ c = .raw ∧ D.RawStep (D.site a) i := by
  cases c with
  | raw => exact ⟨fun he => ⟨rfl,he⟩,fun h => h.2⟩
  | bank => exact iff_of_false (D.site_free a i) (fun h => by cases h.1)

/-- A word records colour and absolute destination for each individual step.
The initial and terminal colours are both raw. -/
inductive Chain (start : D.Occ) : List (Hue × D.Occ) → D.Occ → Prop
  | first {j : D.Occ} : D.RawStep start j → Chain start [(.raw,j)] j
  | append {w : List (Hue × D.Occ)} {j k l : D.Occ} : Chain start w j → D.BankStep j k → D.RawStep k l →
      Chain start (w ++ [(.bank,k),(.raw,l)]) l

variable {D} {w : List (Hue × D.Occ)}

theorem Chain.odd (p : D.Chain i w j) : ∃ n : ℕ, w.length = 2*n+1 := by
  induction p with
  | first => exact ⟨0,rfl⟩
  | append _ _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩

theorem Chain.reverses (p : D.Chain i w j) : D.reading j = D.reverseArrow (D.reading i) := by
  induction p with
  | first h => exact h.reverses
  | append _ e d ih => rw [d.reverses,e.reverses,D.reverse_reverse,ih]

theorem Chain.ne (p : D.Chain i w j) : i ≠ j := by
  rintro rfl
  exact D.reverse_ne _ p.reverses.symm

theorem Chain.identifies {a b : D.Address} (p : D.Chain (D.site a) w (D.site b)) :
    b = D.pair a := by
  apply D.atSide_injective
  rw [D.pair_read,← D.site_read,← D.site_read,p.reverses]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
