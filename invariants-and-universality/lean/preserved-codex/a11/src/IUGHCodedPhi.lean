import IUGHCertificate
import IUGHCopy
import IUGHClosedDominationA11

/-! Four-set certificates on an induced section. Entry n handles the
positive radius n+1. Vertices outside the section are isolated. -/
namespace IUA11
open Set MeasureTheory GH
set_option synthInstance.maxSize 4096

abbrev Hue := Bool × Bool
abbrev Certificate := ℕ → Hue → Code

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]

def Phi (G : SimpleGraph X) (B : Set X) : Set Certificate :=
  {c | ∀ n : ℕ, Pass (slice G B) B (n+1) ℕ (c n)}

theorem phi_analytic {G : SimpleGraph X} (h : MeasurableSet {p : X × X | G.Adj p.1 p.2})
    (B : Par → Set X) (hb : Joint B) :
    AnalyticSet {p : Par × Certificate | p.2 ∉ Phi G (B p.1)} := by
  have hm : MeasurableSet {p : Par × X | p.2 ∈ B p.1} := hb
  let H := fun p : Par × Certificate => slice G (B p.1)
  have had : AP (fun p : (Par × Certificate) × X × X => (H p.1).Adj p.2.1 p.2.2) :=
    AP.ofSet ((hm.preimage (measurable_fst.fst.prodMk measurable_snd.fst)).inter
      ((hm.preimage (measurable_fst.fst.prodMk measurable_snd.snd)).inter
        (h.preimage measurable_snd)))
  have m : AP (fun p : (Par × Certificate) × X => p.2 ∈ B p.1.1) :=
    AP.ofSet (hm.preimage (measurable_fst.fst.prodMk measurable_snd))
  simp only [Phi,mem_ofPred,not_forall]
  exact (AP.some fun n => failPass (B := fun p => B p.1) ℕ had m
    (measurable_snd.eval (a:=n)) (n+1)).analytic

theorem phi_full {G : SimpleGraph X} {c : Certificate} (h : c ∈ Phi G univ) :
    ASI G Hue := by
  intro r hr
  obtain _|n := r
  · omega
  have e : slice G univ = G := by
    ext x y
    exact ⟨fun a => a.2.2, fun a => ⟨mem_univ _,mem_univ _,a⟩⟩
  obtain ⟨hv,hc,hfin⟩ := h n
  rw [e] at hfin
  refine ⟨fun i => read X (c n i),?_,fun x => hc x (mem_univ _),
    fun i v => (large_nat _).mp (hfin i v)⟩
  intro i
  exact AP.sections (f := fun _ : X => c n i) measurable_const
    (fun _ => hv i) measurable_id

theorem profile_codes (G : SimpleGraph X) [G.LocallyFinite]
    (K : Exhaust G) (h : Borels G K) :
    ∃ a : X → Par, Measurable a ∧ ∃ c : Par → Certificate,
      Measurable c ∧ ∀ w B, B ⊆ D a w → c w ∈ Phi G B := by
  obtain ⟨a,ha,s⟩ := IUGHClosedDomination.positive_induced_partitions G K h
  choose g mg hg using fun n => s (n+1) (Nat.succ_pos n)
  have sec (n : ℕ) (i : Hue) :=
    sectionCodes (X:=X) (measurableSet_eq_fun (g := fun _ => i) (mg n) measurable_const)
  choose f mf vf hf using sec
  refine ⟨a,ha,fun w n i => f n i w,Measurable.of_eval fun n =>
    Measurable.of_eval fun i => mf n i,?_⟩
  intro w B hB n
  refine ⟨fun i => vf n i w, fun x _ => ⟨g n (w,x), (hf n _ w x).mpr rfl⟩, ?_⟩
  intro i v
  apply (large_nat _).mpr
  have e : read X (f n i w) = {x | g n (w,x) = i} := Set.ext (hf n i w)
  dsimp only
  rw [e]
  exact (slice_fin G B _ _).mpr (hg n w B hB i) v

end IUA11
