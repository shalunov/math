import NerveSections

/-! Removing a block by taking sections of one output's lower-cone test.
We intersect supports, without choosing or enumerating common lower degrees. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}

structure Observation (Z : TransitiveZF M) where
  val : R M → U
  coded : V (Re Z) val
  degree : ∀ x, IsDeg M (val x)

variable {L : ListIndex Z I} {K : ListIndex Z J}
def observe (a : Base L) (F : Family L K) (j : J) : Observation Z :=
  ⟨out a F j,vout a F (x:=id) (j:=fun _ => j) (V.self _) (V.const (K.box.mem j)),
    out_deg a F j⟩

variable (f g : Observation Z)

def Factors (s : Finset ℕ) : Prop :=
  ∃ p : R M → Prop, D (Re Z) p ∧ Full p ∧ ∀ x y : R M, p x → p y →
    (∀ i ∈ s, row Z i x = row Z i y) → f.val x = f.val y

def Local (s : Finset ℕ) (x d : R M) :=
  Positive (fun z => lower d (f.val (mix Z s x z)))

theorem test {x d : α → R M} (hx : V A (fun p => real (x p).val))
    (hd : V A (fun p => real (d p).val)) :
    D A (fun p => lower (d p) (f.val (x p))) :=
  dlower (r:=d) hd (f.coded.comp (r:=x) hx)

variable (Q : FairRules Z)
include Q

theorem local_coded (s : Finset ℕ) {x d : α → R M}
    (hx : V A (fun p => real (x p).val)) (hd : V A (fun p => real (d p).val)) :
    D A (fun p => Local f s (x p) (d p)) := by
  apply D.not
  apply Q.sections (p:=fun p => ¬ lower (d p.1) (f.val (mix Z s (x p.1) p.2)))
  exact (test f (x:=fun p : α × R M => mix Z s (x p.1) p.2) (d:=fun p : α × R M => d p.1)
    (vmix s (x:=fun p => x p.1) (y:=Prod.snd) (hx.up _) (V.snd _ _)) (hd.up _)).not

theorem factor_mix {s : Finset ℕ} (h : Factors f s) :
    Full (fun x => Full fun y => f.val x = f.val (mix Z s x y)) := by
  obtain ⟨p,cp,hp,e⟩ := h
  have hmix := (Q.resample cp s).mpr hp
  exact (hp.both Z hmix).mono fun x h => h.2.mono fun y hy =>
    e _ _ h.1 hy (fun _ hi => (mix_row hi x y).symm)

theorem start_local {s : Finset ℕ} (h : Factors f s) :
    Full (fun x => ∀ d : R M, lower d (f.val x) → Local f s x d) := by
  apply (factor_mix f Q h).mono
  intro x hx d hd
  exact positive_of_full Q (hx.mono (fun _ he => he ▸ hd))

theorem drop_one (s t : Finset ℕ) (x d : R M)
    (h : ¬ Local f (s ∩ t) x d) :
    Full fun y => ¬ Local f s (mix Z t x y) d := by
  have k := not_not.mp h
  have c := (test f (A:=Re Z) (x:=fun z => mix Z (s ∩ t) x z) (d:=fun _ => d)
    (vmix _ (x:=fun _ => x) (y:=id) (V.const x.property) (V.self _))
    (V.const d.property)).not
  apply ((Q.resample c s).mpr k).mono
  intro y hy l
  exact l (hy.mono (fun z hz => by simpa only [mix_nested] using hz))

theorem trim (s t : Finset ℕ) (hg : Factors g t) :
    Full (fun x => ∀ d : R M, lower d (g.val x) → Local f s x d → Local f (s ∩ t) x d) := by
  let B := (Re Z).prod (Re Z)
  have h₁ := V.fst (Re Z) (Re Z)
  have h₂ := V.snd (Re Z) (Re Z)
  have rel := D.each (Re Z) ((test g (x:=Prod.fst) (d:=Prod.snd) h₁ h₂).imp
    ((local_coded f Q s (x:=Prod.fst) (d:=Prod.snd) h₁ h₂).imp
      (local_coded f Q (s ∩ t) (x:=Prod.fst) (d:=Prod.snd) h₁ h₂)))
  apply (Q.resample rel t).mp
  apply (factor_mix g Q hg).mono
  intro x he
  let q (p : R M × R M) := Local f s (mix Z t x p.2) p.1 → Local f (s ∩ t) x p.1
  have cq : D B q :=
    (local_coded f Q s (x:=fun p => mix Z t x p.2) (d:=Prod.fst)
      (vmix t (x:=fun _ => x) (y:=Prod.snd) (V.const x.property) h₂) h₁).imp
      (local_coded f Q (s ∩ t) (x:=fun _ => x) (d:=Prod.fst) (V.const x.property) h₁)
  have k : Full (fun y => ∀ d, lower d (g.val x) → q (d,y)) := by
    apply full_lower Q cq (g.degree x)
    intro d _
    by_cases h : Local f (s ∩ t) x d
    · exact full_of_all Z fun _ _ => h
    exact (drop_one f Q s t x d h).mono fun _ hn hp => (hn hp).elim
  apply (he.both Z k).mono
  intro y hy d hd l
  have h := hy.2 d (hy.1.symm ▸ hd) l
  change Local f (s ∩ t) (mix Z t x y) d
  unfold Local
  simp only [mix_same (s ∩ t) t Finset.inter_subset_right]
  exact h

end IU223
