import IUPrintedErasureAnalyticWFDiagonalStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3500000

abbrev BaireCode := ℕ→ℕ

def cylinder (s : List ℕ) : Set BaireCode := {p | tape p s.length=s}

theorem mem_cylinder_tape (p : BaireCode) (n : ℕ) : p∈cylinder (tape p n) := by
  change tape p (tape p n).length=tape p n
  rw [tape_length]

theorem common_cylinder_agree {s : List ℕ} {p q : BaireCode}
    (hp : p∈cylinder s) (hq : q∈cylinder s) (i : ℕ) (hi : i<s.length) : p i=q i :=
  (tape_eq_iff p q s.length).mp (hp.trans hq.symm) i hi

theorem cylinder_tape_subset {s : List ℕ} {p : BaireCode} (hp : p∈cylinder s)
    {n : ℕ} (hn : s.length≤n) : cylinder (tape p n)⊆cylinder s := by
  intro q hq
  have hq' : tape q n=tape p n := by simpa only [cylinder,mem_ofPred_eq,tape_length] using hq
  change tape q s.length=s
  exact ((tape_eq_iff q p s.length).2 (fun i hi=>(tape_eq_iff q p n).1 hq' i (hi.trans_le hn))).trans hp

theorem cylinder_closed (s : List ℕ) : IsClosed (cylinder s) := by
  by_cases h : (cylinder s).Nonempty
  · obtain ⟨p,hp⟩ := h
    have e : cylinder s=⋂ i : {i : ℕ // i<s.length},{q : BaireCode | q i.1=p i.1} := by
      ext q
      simp only [mem_iInter,mem_ofPred_eq]
      exact ⟨fun hq i=>common_cylinder_agree hq hp i.1 i.2,
        fun h=>((tape_eq_iff q p s.length).2 (fun i hi=>h ⟨i,hi⟩)).trans hp⟩
    rw [e]
    exact isClosed_iInter (fun i=>isClosed_eq (continuous_apply i.1) continuous_const)
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isClosed_empty

theorem cylinder_inside {U : Set BaireCode} (hU : IsOpen U) {p : BaireCode} (hp : p∈U) :
    ∃ n,cylinder (tape p n)⊆U := by
  by_contra! h
  have H (n : ℕ) : ∃ q,q∈cylinder (tape p n) ∧ q∉U := not_subset.mp (h n)
  choose q hq hOut using H
  have hLim : Tendsto q atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have e : (fun n=>q n k)=ᶠ[atTop] fun _=>p k := (eventually_ge_atTop (k+1)).mono (fun n hn=>by
      have hk : k<(tape p n).length := by rw [tape_length]; exact Nat.lt_of_succ_le hn
      exact common_cylinder_agree (hq n) (mem_cylinder_tape p n) k hk)
    exact (tendsto_congr' e).mpr tendsto_const_nhds
  exact hU.isClosed_compl.mem_of_tendsto hLim (Eventually.of_forall hOut) hp

theorem cylinder_refine {U : Set BaireCode} (hU : IsOpen U) {p : BaireCode} {s : List ℕ}
    (hp : p∈U) (hs : p∈cylinder s) (k : ℕ) :
    ∃ r,p∈cylinder r ∧ cylinder r⊆cylinder s ∧ cylinder r⊆U ∧ k≤r.length := by
  obtain ⟨n,hn⟩ := cylinder_inside hU hp
  let m := max n (max k s.length)
  let r := tape p m
  refine ⟨r,mem_cylinder_tape p m,cylinder_tape_subset hs ?_,?_,?_⟩
  · exact (le_max_right k s.length).trans (le_max_right n _)
  · exact (cylinder_tape_subset (mem_cylinder_tape p n) (by rw [tape_length]; exact le_max_left _ _)).trans hn
  · rw [tape_length]
    exact (le_max_left k s.length).trans (le_max_right n _)

variable {Y : Type u} {Z : Type v} (f : BaireCode→Y) (g : BaireCode→Z)

def seenIn (y : Y) (s : List ℕ) : Set Z :=
  g '' (cylinder s ∩ {p | f p=y})

def rareImage (y : Y) : Set Z :=
  ⋃ s : {s : List ℕ // (seenIn f g y s).Countable},seenIn f g y s.1

theorem rareImage_countable (y : Y) : (rareImage f g y).Countable :=
  Set.countable_iUnion fun s=>s.2

theorem protected_seen_uncountable (y : Y) (s : List ℕ)
    {p : BaireCode} (hp : p∈cylinder s) (hf : f p=y) (hg : g p∉rareImage f g y) :
    ¬(seenIn f g y s).Countable := by
  intro h
  exact hg (mem_iUnion.mpr ⟨⟨s,h⟩,⟨p,⟨hp,hf⟩,rfl⟩⟩)

theorem choose_two_protected_distinct (y : Y) (s : List ℕ)
    (hu : ¬(seenIn f g y s).Countable) :
    ∃ p q, p∈cylinder s ∧ q∈cylinder s ∧ f p=y ∧ f q=y ∧
      g p∉rareImage f g y ∧ g q∉rareImage f g y ∧ g p≠g q := by
  let A := seenIn f g y s \ rareImage f g y
  have hA : ¬A.Countable := by
    intro h
    have hU := h.union (rareImage_countable f g y)
    apply hu (hU.mono ?_)
    intro z hz
    by_cases hR : z∈rareImage f g y
    · exact Or.inr hR
    · exact Or.inl ⟨hz,hR⟩
  have hn : ¬A.Subsingleton := fun h=>hA h.countable
  have hn' : ∃ x∈A,∃ y∈A,x≠y := not_subsingleton_iff.mp hn
  obtain ⟨_,⟨⟨p,⟨hp,hfp⟩,rfl⟩,hRp⟩,_,⟨⟨q,⟨hq,hfq⟩,rfl⟩,hRq⟩,hneq⟩ := hn'
  exact ⟨p,q,hp,hq,hfp,hfq,hRp,hRq,hneq⟩

/-- Split across genuinely distinct projected values, then retain
two cylinders whose whole g-images are disjoint. -/
theorem split_protected [TopologicalSpace Z] [T2Space Z] (hg : Continuous g)
    (y : Y) (s : List ℕ) (k : ℕ) (hu : ¬(seenIn f g y s).Countable) :
    ∃ (c : Bool→List ℕ) (p : Bool→BaireCode),
      (∀ b,p b∈cylinder (c b) ∧ f (p b)=y ∧ g (p b)∉rareImage f g y ∧
        cylinder (c b)⊆cylinder s ∧ k≤(c b).length) ∧
      Disjoint (g '' cylinder (c false)) (g '' cylinder (c true)) := by
  obtain ⟨p₀,p₁,hp₀,hp₁,hf₀,hf₁,hR₀,hR₁,hNe⟩ := choose_two_protected_distinct f g y s hu
  obtain ⟨U,V,hU,hV,hU₀,hV₁,dis⟩ := t2_separation hNe
  obtain ⟨s₀,hs₀,hb₀,hu₀,hl₀⟩ := cylinder_refine (hU.preimage hg) hU₀ hp₀ k
  obtain ⟨s₁,hs₁,hb₁,hv₁,hl₁⟩ := cylinder_refine (hV.preimage hg) hV₁ hp₁ k
  let c (b : Bool) := if b then s₁ else s₀
  let p (b : Bool) := if b then p₁ else p₀
  refine ⟨c,p,?_,?_⟩
  · intro b
    cases b
    · exact ⟨hs₀,hf₀,hR₀,hb₀,hl₀⟩
    · exact ⟨hs₁,hf₁,hR₁,hb₁,hl₁⟩
  · exact dis.mono (image_subset_iff.mpr hu₀) (image_subset_iff.mpr hv₁)

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.split_protected
