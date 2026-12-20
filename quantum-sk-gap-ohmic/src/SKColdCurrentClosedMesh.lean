module
public import SKColdCurrentTranscript
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

variable {E V : Type}

/-- Terminal, monotonic, valid exploration on the same trace state that records
the future physical lifted route (not a separate bare graph BFS). -/
theorem logged_final {src dst : E → V} {n : E → ℕ} {L : Finset E}
    {score : TraceState E V → E → ℕ} (hd : ∀ s e, n e≤score s e)
    {fuel : ℕ} {s : TraceState E V}
    (hs : scannedSafe src dst n L s.base) (hf : s.base.untouched.card≤fuel) :
    let out := (logged src dst score fuel s).1.base
    s.base.reached ⊆ out.reached ∧ scannedSafe src dst n L out ∧
      ¬(pending src dst out).Nonempty := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨Finset.Subset.refl _,hs,?_⟩
    intro h
    have hp := pending_untouched h.choose_spec
    have hz := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)
    exact Finset.notMem_empty _ (hz ▸ hp)
  | succ fuel ih =>
    unfold logged
    split
    · next hh =>
      let e := hh.choose
      let q := score s e
      have ht := pending_untouched hh.choose_spec
      have hc : (commit src dst s e q).base.untouched.card ≤ fuel := by
        change (s.base.untouched.erase e).card ≤ fuel
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨hm, hg, hn⟩ := ih (s := commit src dst s e q)
        (test_scannedSafe (hd _ _) hs) hc
      exact ⟨(test_reached_mono src dst (fun _ _ => q) s.base e).trans hm,hg,hn⟩
    · next h =>
      exact ⟨Finset.Subset.refl _,hs,h⟩

theorem logged_root_source_reach [Fintype E] (src dst : E → V) (n : E → ℕ)
    {a b : V} (hsource : parity src dst (fun e => (n e : Parity))=endpointParity a b)
    (score : TraceState E V → E → ℕ) (hd : ∀ s e, n e≤score s e) :
    ∃ p : List E, p=(logged src dst score (Fintype.card E)
      ⟨⟨{a},univ⟩,fun _ => []⟩).1.route b ∧ LabelWalk src dst a p b := by
  let s : TraceState E V := ⟨⟨{a},univ⟩,fun _ => []⟩
  have hs : scannedSafe src dst n univ s.base :=
    ⟨Finset.Subset.refl _,fun e he hn => False.elim (hn he)⟩
  obtain ⟨hr,hsafe,hterm⟩ := logged_final (src := src) (dst := dst) (score := score) hd
    (s := s) hs (fuel := Fintype.card E) Finset.card_univ.le
  have ha : a∈(logged src dst score (Fintype.card E) s).1.base.reached :=
    hr (Finset.mem_singleton_self a)
  have hb : b∈(logged src dst score (Fintype.card E) s).1.base.reached := by
    by_contra hn
    obtain ⟨e,he,hpos⟩ := positive_source_exit _ src dst n ha hn hsource
    have hu : e∉(logged src dst score (Fintype.card E) s).1.base.untouched :=
      fun hu => hterm ⟨e,Finset.mem_filter.mpr ⟨hu,he⟩⟩
    rcases hsafe.2 e (Finset.mem_univ _) hu with hz|⟨h1,h2⟩
    · omega
    · exact he.elim (fun k => k.2 h2) (fun k => k.2 h1)
  have hstart : liveRoutes src dst a s := by
    intro v hv
    obtain rfl : v=a := Finset.mem_singleton.mp hv
    exact LabelWalk.nil
  exact ⟨_,rfl,logged_routes _ hstart _ hb⟩

def supportedRoutes (cap : E → ℕ) (s : TraceState E V) : Prop :=
  ∀ v∈s.base.reached, ∀ e∈s.route v, 0 < cap e

theorem commit_supported {src dst : E → V} {cap : E → ℕ}
    {s : TraceState E V} {e : E} (hcut : crosses s.base.reached (src e) (dst e))
    (hs : supportedRoutes cap s) {q : ℕ} (hq : q≤cap e) :
    supportedRoutes cap (commit src dst s e q) := by
  intro v hv f hf
  by_cases h0 : q=0
  · exact hs v (by simpa [commit,test,h0] using hv) f (by simpa [commit,h0] using hf)
  · obtain ⟨ha,hb,hdir⟩ := cut_orientation hcut
    by_cases he : v=newEnd src dst s e
    · have hf' : f∈s.route (sourceEnd src dst s e) ∨ f=e := by
        simpa [commit,h0,he] using hf
      rcases hf' with h|rfl
      · exact hs _ ha f h
      · omega
    · have hh : v=src e ∨ v=dst e ∨ v∈s.base.reached := by
        simpa [commit,test,h0] using hv
      have hold : v∈s.base.reached := by
        rcases hh with hh|hh|hh
        · rcases hdir with k|k
          · exact (hh.trans k.1).symm ▸ ha
          · exact False.elim (he (hh.trans k.2))
        · rcases hdir with k|k
          · exact False.elim (he (hh.trans k.2))
          · exact (hh.trans k.1).symm ▸ ha
        · exact hh
      exact hs _ hold f (by simpa [commit,h0,he] using hf)

theorem logged_supported {src dst : E → V} {cap : E → ℕ}
    {score : TraceState E V → E → ℕ} (hd : ∀ s e, score s e≤cap e)
    (fuel : ℕ) {s : TraceState E V} (hs : supportedRoutes cap s) :
    supportedRoutes cap (logged src dst score fuel s).1 := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
    rw [logged]
    split
    · next h => exact ih (commit_supported (Finset.mem_filter.mp h.choose_spec).2 hs (hd _ _))
    · exact hs

def CopyWalk.append {src dst : E → V} {a b c : V}
    (p : CopyWalk src dst a b) (q : CopyWalk src dst b c) : CopyWalk src dst a c :=
  match p with
  | .nil _ => q
  | .step e h p' => .step e h (p'.append q)

theorem copy_path_from_labels {src dst : E → V} {a b : V} {es : List E}
    (path : LabelWalk src dst a es b) (cap : E → ℕ)
    (hcap : ∀ e∈es,0 < cap e) :
    Nonempty (CopyWalk (src ∘ Sigma.fst : Copies cap → V) (dst ∘ Sigma.fst) a b) := by
  induction path with
  | nil => exact ⟨CopyWalk.nil _⟩
  | @snoc es u v e path he ih =>
    obtain ⟨p⟩ := ih (fun f hf => hcap f (List.mem_append_left _ hf))
    let q := chosenCopy cap e (hcap e (by simp))
    have hq : ((src ∘ Sigma.fst) q=u ∧ (dst ∘ Sigma.fst) q=v) ∨
        ((src ∘ Sigma.fst) q=v ∧ (dst ∘ Sigma.fst) q=u) := by
      rcases he with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h.2,h.1⟩
    exact ⟨p.append (.step q hq (.nil _))⟩

theorem parity_orbitCurrent [Fintype E] (src dst : E → V) (cap : E → ℕ) (c : Copies cap → Parity) :
    parity src dst (fun e => (orbitCurrent cap c e : Parity)) =
      parity (src ∘ Sigma.fst) (dst ∘ Sigma.fst) c := by
  funext v
  change (∑ e, (↑(orbitCurrent cap c e) : Parity)*endpointParity (src e) (dst e) v) =
    ∑ q : (Σ e : E, Fin (cap e)), c q * endpointParity (src q.1) (dst q.1) v
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  rw [orbitCurrent,Nat.cast_sum,Finset.sum_mul]
  simp

/-- At fixed combined multiplicity the source-bearing color yields a path
through positive-capacity copies. This is the same-graph input for GKS. -/
theorem copy_path_of_parity [Fintype E] (src dst : E → V) (cap : E → ℕ)
    (c : Copies cap → Parity) {a b : V}
    (h : parity (src ∘ Sigma.fst) (dst ∘ Sigma.fst) c=endpointParity a b) :
    Nonempty (CopyWalk (src ∘ Sigma.fst : Copies cap → V) (dst ∘ Sigma.fst) a b) := by
  let score : TraceState E V → E → ℕ := fun _ e => cap e
  have support : ∀ s e, orbitCurrent cap c e≤score s e := fun _ e => by
    have h := orbitCurrent_total cap c e
    change orbitCurrent cap c e ≤ cap e
    omega
  have hp := (parity_orbitCurrent src dst cap c).trans h
  obtain ⟨p,he,walk⟩ := logged_root_source_reach src dst (orbitCurrent cap c) hp score support
  apply copy_path_from_labels walk cap
  rw [he]
  apply logged_supported (src := src) (dst := dst) (score := score) (fun _ _ => le_rfl)
  · intro v hv f hf
    exact False.elim (List.not_mem_nil hf)
  · -- the path is at the source-certified reached endpoint
    obtain ⟨h1,h2,h3⟩ := logged_final (src := src) (dst := dst) (score := score)
      support (s := ⟨⟨{a},univ⟩,fun _ => []⟩)
      (L := univ) (fuel := Fintype.card E)
      ⟨Finset.Subset.refl _,fun e he hn => False.elim (hn he)⟩ Finset.card_univ.le
    by_contra hb
    obtain ⟨e,he,hpos⟩ := positive_source_exit _ src dst (orbitCurrent cap c)
      (h1 (Finset.mem_singleton_self a)) hb hp
    have hur := fun hm => h3 ⟨e,Finset.mem_filter.mpr ⟨hm,he⟩⟩
    exact (h2.2 e (Finset.mem_univ _) hur).elim (fun hz => (Nat.ne_of_gt hpos) hz)
      (fun hh => he.elim (fun hc => hc.2 hh.2) (fun hc => hc.2 hh.1))

end SKCold.Current
end

#print axioms SKCold.Current.logged_final
#print axioms SKCold.Current.logged_root_source_reach
#print axioms SKCold.Current.parity_orbitCurrent
#print axioms SKCold.Current.copy_path_of_parity
