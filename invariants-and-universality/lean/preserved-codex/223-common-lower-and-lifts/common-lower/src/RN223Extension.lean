import RN223Fibre
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {B L R E : M.obj}

def ZeroOne (M : Model.{u}) :=
  ∀ {I}, CountableIn M I → ∀ P, D (base M) P →
    (∀ r t, Rows M I r → Rows M I t → FlipPair M I r t → (P r ↔ P t)) →
    Typical M I P ∨ Null M I P

theorem fair (ad : AD M) (sec : Sections M) (z : ZeroOne M) : FairFacts M :=
  ⟨sec,full_product,simultaneous_of_ad ad,z⟩

theorem vector_zero_one (z : ZeroOne M) (c : CountableIn M I) (J a H E : M.obj) :
    Typical M I (fun r => M.mem (vector M I J a H r) E) ∨
    Null M I (fun r => M.mem (vector M I J a H r) E) := by
  apply z c _ (by cp223)
  intro r t _ _ k
  unfold vector Output
  rw [flip_draw k]

theorem product_zero_one (z : ZeroOne M) (I J a H p e E : M.obj) :
    Typical M M.omega (fun t => M.mem (product M I J a H p e t) E) ∨
    Null M M.omega (fun t => M.mem (product M I J a H p e t) E) := by
  apply z (countable_omega M)
  · unfold product
    apply V.mem _ (V.const _)
    apply V.pick (r:=fun t => ArrayOf M J
      (fun j => Output M I a (read M H j) (copy M I p (slot M e j) t))) (V.const _)
    unfold ArrayOf Output slot
    cp223
  intro r t _ _ k
  apply iff_of_eq
  apply congrArg (fun x => M.mem x E)
  apply array_eq (product_spec _ _ _ _ _ _ _ _) (product_spec _ _ _ _ _ _ _ _)
  intro j _
  unfold Output
  have v : FlipPair M I (copy M I p (slot M e j) r) (copy M I p (slot M e j) t) := by
    intro i hi
    unfold copy
    rw [sel_at (vaddr _ _ _) _ hi,sel_at (vaddr _ _ _) _ hi]
    exact k _ (N.ok _)
  rw [flip_draw v]

def Can (M : Model.{u}) (I F a Y E d : M.obj) :=
  ∃ r, Rows M I r ∧ M.mem r E ∧ Exact M I F a r d ∧ Output M I a Y r = d

/-- Every positive raw section supplies a witness at almost every
alternative next degree. The witness satisfies the exact support test. -/
theorem next_degree (z : ZeroOne M) (c : CountableIn M I) (y : OneOutput M I Y)
    (s : Reads M I F a Y) (h : Matches M I a Y L R)
    (b : Positive M I (fun r => M.mem r E)) :
    Typical M L (fun t => Can M I F a Y E (Raw M R t)) := by
  apply (marginal y h (Can M I F a Y E) (by unfold Can Exact Output X row; cp223)).mp
  let P := fun r => Can M I F a Y E (Output M I a Y r)
  have k : Typical M I P ∨ Null M I P := by
    apply z c P (by unfold P Can Exact Output X row; cp223)
    intro r t _ _ l
    unfold P Output
    rw [flip_draw l]
  refine k.resolve_right ?_
  intro n
  have neg : Typical M I (fun t => ¬ P t) := n.subset (fun _ _ e => byContradiction e)
  apply b
  apply Null.subset (typical_pair (read_exact s) neg)
  exact fun r hr u v => v.2 ⟨r,hr,u,v.1,rfl⟩

/-- A whole bank of sections indexed by raw histories, including all
support representatives lying below the prescribed finite degrees.
No compactness or infinite continuation principle is assumed. -/
theorem extend_histories (ad : AD M) (z : ZeroOne M) (c : CountableIn M I)
    (q : CountableIn M L) (y : OneOutput M I Y) (s : Reads M I F a Y)
    (h : Matches M I a Y L R) (u : FiniteIn M U)
    (b : FiniteIn M B) (g : DegreeSet M B) (E : M.obj) :
    Typical M L (fun t => ∀ r, Under M U B r →
      Positive M I (fun v => M.mem v (read M E r)) →
      Can M I F a Y (read M E r) (Raw M R t)) := by
  obtain ⟨A,w,v⟩ := histories u b g
  let P := fun r t => Positive M I (fun v => M.mem v (read M E r)) →
    Can M I F a Y (read M E r) (Raw M R t)
  have d : D (base M).up (fun x => P x.1 x.2) := by
    unfold P Positive Can Exact Output X Raw row; cp223
  apply (simultaneous_of_ad ad q w P d ?_).imp
  · exact fun _ _ a r hr => a _ ((v r).mpr hr)
  intro r _
  by_cases p : Positive M I (fun v => M.mem v (read M E r))
  · exact (next_degree z c y s h p).imp (fun _ _ t _ => t)
  exact typical_all fun _ _ x => (p x).elim

end IU223FO
