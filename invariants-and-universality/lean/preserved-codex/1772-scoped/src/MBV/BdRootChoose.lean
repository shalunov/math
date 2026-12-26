import MBV.BdRootCycle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 460000
noncomputable section
universe u
namespace MixedBV.Wood.Orientation
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
    {c d : PosetRO P} {r x y z : DeltaCount.Stage ρ}
    {T : Finset (DeltaCount.Stage ρ)}

/-- Boolean connectivity is the join over all pieces supporting a finite
path. The paths can vary from piece to piece. -/
def link (G : BooleanSimpleGraph B V) (x r : V) : B :=
  ⨆ d : {d : B // ∃ S, Path G d r x S}, d.val

theorem Path.linked (p : Path G c r x T) : c ≤ link G x r :=
  le_iSup (fun d : {d : B // ∃ S, Path G d r x S} => d.val) ⟨c,T,p⟩

/-- A root has no smaller connected vertex in the checked well-order. -/
def root (G : BooleanSimpleGraph B V) (r : V) : B :=
  (⨆ y : Iio r, link G r y.val)ᶜ

theorem selected (p : Path G c r x T) (h : c ≤ leastRead (link G x) r) :
    c ≤ root G r := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  rw [inf_iSup_eq]
  refine iSup_le fun y => ?_
  unfold link
  rw [inf_iSup_eq]
  refine iSup_le fun d => ?_
  obtain ⟨S,q⟩ := d.property
  obtain ⟨U,_,path⟩ := (q.restrict (inf_le_right : c ⊓ d.val ≤ d.val)).join
    (p.restrict inf_le_left)
  have low : c ⊓ d.val ≤ ⨆ z : Iio r, link G x z.val :=
    le_iSup_of_le y path.linked
  exact (le_inf low (inf_le_left.trans (h.trans inf_le_right))).trans_eq inf_compl_eq_bot

/-- To prove an inequality at x, it suffices to prove it on every piece
where a path from the least member of its component is fixed. -/
theorem by_root (G : BooleanSimpleGraph B V) (x : V) {a b : B}
    (step : ∀ (d : B) (r : V) (T : Finset V), d ≤ a → d ≤ root G r →
      Path G d r x T → d ≤ b) : a ≤ b := by
  have all : a ≤ ⨆ r, leastRead (link G x) r := by
    rw [leastRead_cover]
    exact le_iSup_of_le x (Path.start (G := G) (r := x) (c := a)).linked
  apply Plain.below_cover all
  intro r c hc h
  have sub : c ≤ link G x r := h.trans inf_le_left
  unfold link at sub
  apply Plain.below_cover sub
  intro v d hd hv
  obtain ⟨S,p⟩ := v.property
  exact step d r S (hd.trans hc) (selected (p.restrict hv) (hd.trans h)) (p.restrict hv)

theorem excludes (p : Path G c x y T) (h : c ≤ root G y) (lt : x < y) :
    c ≤ ⊥ := by
  have early : c ≤ ⨆ z : Iio y, link G y z.val := le_iSup_of_le ⟨x,lt⟩ p.linked
  exact (le_inf early h).trans_eq inf_compl_eq_bot

theorem same_root (p : Path G c x y T) (hx : c ≤ root G x) (hy : c ≤ root G y)
    (nz : ¬c ≤ ⊥) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (nz (excludes p hy h)).elim
  · exact h
  · obtain ⟨S,_,q⟩ := p.reverse
    exact (nz (excludes q hx h)).elim

theorem common_root {s : V} {U : Finset V} (p : Path G c r x T) (q : Path G c s x U)
    (hr : c ≤ root G r) (hs : c ≤ root G s) (nz : ¬c ≤ ⊥) : r = s := by
  obtain ⟨S,_,w⟩ := q.reverse
  obtain ⟨L,_,v⟩ := p.join w
  exact same_root v hr hs nz

#print axioms Path.linked
#print axioms selected
#print axioms by_root
#print axioms excludes
#print axioms same_root
#print axioms common_root
end MixedBV.Wood.Orientation
end
