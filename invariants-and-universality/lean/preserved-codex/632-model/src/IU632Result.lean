import IU632Numeral
import IU632Three

/-! Theorem 6.3.2 (Sums), Choice-on-Quotients.tex 205–212, 235–245, 378–405.
All functions, including both packed families of maps, are internal graphs. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {κ : M.obj} {n : N M}

private theorem reindex {A B : M.obj → Prop} {g : M.obj} {F : M.obj → M.obj}
    (setA : ∃ D, ∀ p, M.mem p D ↔ A p)
    (d : V (base M) F) (s : ∀ p, A p → B (F p))
    (h : graph M.mem g B (fun α => M.mem α κ)) :
    ∃ G, graph M.mem G A (fun α => M.mem α κ) ∧
      ∀ p t α, A p → F p = t → app M.mem g t α → app M.mem G p α := by
  obtain ⟨D,hD⟩ := setA
  have range (p) (hp : M.mem p D) : M.mem (read M g (F p)) κ := by
    obtain ⟨x,⟨hx,k⟩,_⟩ := h.2 _ (s p ((hD _).mp hp))
    rwa [read_spec h k]
  obtain ⟨G,u,v⟩ := graph_exists_on D (B:=fun x => M.mem x κ) ((V.const g).rd d) range
  have e : (fun p => M.mem p D) = A := funext fun p => propext (hD p)
  rw [e] at u
  refine ⟨G,u,?_⟩
  rintro p _ α hp rfl a
  rw [← read_spec h a]
  exact v p ((hD _).mpr hp)

theorem listed_iff (hk : M.Ordinal κ) :
    (∃ f g, Roster n κ f g ∧ Covers n κ f g) ↔ Listed n κ := by
  constructor
  · rintro ⟨f,g,⟨hf,hg⟩,c⟩
    obtain ⟨G,hG,e⟩ := reindex (g_domain_set hk n) (v_record n κ)
      (fun _ => record_domain hk) hg
    rw [low_dom_eq hk] at hf
    refine ⟨f,G,hf,hG,?_⟩
    intro B hB α hα
    rcases c B hB α hα with ⟨r,y,hr,l,b,a⟩|⟨t,y,h,u,b,a⟩
    · exact .inl ⟨_,⟨r,y,hr,b,((low_iff hk).mp l).2,rfl⟩,a⟩
    · obtain ⟨p,hp,d⟩ := to_index hk h u b
      have hpk : GDom n κ p := number_eq hk d ▸ number_domain hk h
      exact .inr ⟨p,hp,e p t α hpk (record_eq hk d) a⟩

  · rintro ⟨f,G,hf,hG,c⟩
    obtain ⟨g,hg,e⟩ := reindex (high_set n κ) (v_number n κ)
      (fun _ => number_domain hk) hG
    rw [← low_dom_eq hk] at hf
    refine ⟨f,g,⟨hf,hg⟩,?_⟩
    intro B hB α hα
    rcases c B hB α hα with ⟨p,⟨r,y,hr,b,k,rfl⟩,a⟩|⟨p,hp,a⟩
    · have l := (low_iff hk).mpr ⟨fun x hx => hB.1 x (b x hx),k⟩
      exact .inl ⟨r,y,hr,l,b,a⟩
    · obtain ⟨t,y,h,u,b,d⟩ := from_index hk hB.1 hp
      exact .inr ⟨t,y,h,u,b,e t p α h (number_eq hk d) a⟩

/-- The only set-theoretic hypotheses are the membership model and AD.
The sizes and all tuple lengths belong to that same model. -/
theorem printed_sums_6_3_2 (M : Model.{u}) (ad : AD M) {θ κ : M.obj}
    (ht : IsTheta M θ) (hk : InfiniteInitial M κ) (hle : θ = κ ∨ M.mem θ κ)
    (n : N M) (hn : S (S 1) ≤ n) :
    (∃ W, Witness M n (sumSet M κ) W) ↔ Listed n κ :=
  (assignment_iff ad hk ht hle hn).trans (listed_iff hk.1)

/-- At three inputs there are only ordinal maps, with 3, 6, 6 indices. -/
theorem printed_sums_6_3_2_three (M : Model.{u}) (ad : AD M) {θ κ : M.obj}
    (ht : IsTheta M θ) (hk : InfiniteInitial M κ) (hle : θ = κ ∨ M.mem θ κ) :
    (∃ W, Witness M (S (S 1)) (sumSet M κ) W) ↔ ThreeListed M κ :=
  (printed_sums_6_3_2 M ad ht hk hle _ (refl _)).trans (three_iff M κ)

end InvariantsUniversality.Chapter6.InternalJ
