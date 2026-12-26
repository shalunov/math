import MBV.FilPlainPick

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 450000
noncomputable section
universe u
namespace MixedBV.Plain
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ k : Cardinal.{u}}
local notation "I" => CardTail ρ k true
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B

variable {hr : ℵ₀ ≤ ρ} {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
  {D : Data P ρ k} {F : GuestFilter (P := P) G k hr}
  {i j : CardTail ρ k true}

theorem below_cover {T : Type u} {c b : B} {f : T → B} (h : c ≤ ⨆ t, f t)
    (step : ∀ t (d : B), d ≤ c → d ≤ f t → d ≤ b) : c ≤ b := by
  apply (le_inf le_rfl h).trans
  rw [inf_iSup_eq]
  exact iSup_le fun t => step t _ inf_le_left inf_le_right

namespace Plan
variable (R : Plan D F)

/-- A point is available on the joint piece of the first entry, degree,
chart slot, embedded position and both vector choices. -/
def event (x : V) (i : I) (a : Label i) (u : Slot i) : B :=
  ((F.atEntry x i ⊓ starDegree G x a.2.1) ⊓
    ((R.chart i).t.a u x ⊓ (R.chart i).f u a.1)) ⊓
    (R.common i a.2.2.1 ⊓ R.preimage i u a.2.2.2)

def available (x : V) (a : Point ρ k) : B := ⨆ u, R.event x a.1 a.2 u

theorem full (x : V) : (⨆ a, R.available x a) = ⊤ := by
  apply top_unique
  apply (F.hits x).ge.trans
  refine iSup_le fun i => ?_
  have covered : F.atEntry x i ≤ ⨆ u, (R.chart i).t.a u x :=
    (F.inside x i).trans_eq ((R.chart i).exactCut x).symm
  apply below_cover covered
  intro u c hc hu
  apply below_cover (le_top.trans_eq (F.degree x).symm)
  intro d r rc rd
  apply below_cover (le_top.trans_eq ((R.chart i).func.1 u).symm)
  intro z s sr sz
  apply below_cover (le_top.trans_eq (R.allCommon i).symm)
  intro a t ts ta
  apply below_cover (le_top.trans_eq (R.allPre i u).symm)
  intro p q qt qp
  have qs := qt.trans ts
  have qr := qs.trans sr
  have qc := qr.trans rc
  apply le_iSup_of_le (⟨i,z,d,a,p⟩ : Point ρ k)
  apply le_iSup_of_le u
  exact le_inf (le_inf (le_inf (qc.trans hc) (qr.trans rd))
    (le_inf (qc.trans hu) (qs.trans sz))) (le_inf (qt.trans ta) qp)

theorem separate (x y : V) (a : Point ρ k) (ne : x ≠ y) :
    Disjoint (R.available x a) (R.available y a) := by
  apply disjoint_iff_inf_le.mpr
  unfold available
  rw [iSup_inf_eq]
  refine iSup_le fun u => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun v => ?_
  rcases eq_or_ne u v with rfl|h
  · have sep := (R.chart a.1).t.single u x y ne
    exact (inf_le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans (disjoint_iff_inf_le.mp sep)
  · have sep := (R.chart a.1).injective u v a.2.1 h
    exact (inf_le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans (disjoint_iff_inf_le.mp sep)

theorem forward {x y : V} {a : Label i} {b : Label j} {u : Slot i} {v : Slot j} {d : B}
    (h : entry i < entry j) (hx : d ≤ R.event x i a u) (hy : d ≤ R.event y j b v) :
    d ⊓ G.bit x y = d ⊓ D.bit ⟨i,a⟩ ⟨j,b⟩ := by
  rw [D.earlier h,Data.gated]
  by_cases hd : degValue a.2.1 < entry j
  · rw [ite_eq_left hd,inf_bot_eq]
    have hx' := hx.trans (inf_le_left.trans inf_le_left)
    have hy' := hy.trans (inf_le_left.trans inf_le_left)
    have both := le_inf (hx'.trans inf_le_left) (hy'.trans inf_le_left)
    exact bot_unique ((inf_le_inf (le_inf both (hx'.trans inf_le_right)) le_rfl).trans_eq
      (F.no_cross x y i j a.2.1 h hd))
  rw [ite_eq_right hd]
  have sx := hx.trans (inf_le_left.trans inf_le_right)
  have sy := hy.trans (inf_le_left.trans inf_le_right)
  exact R.cross (u := u) (v := v) (sx.trans inf_le_left) (sy.trans inf_le_left)
    (sy.trans inf_le_right) (hy.trans (inf_le_right.trans inf_le_left))
    (hx.trans (inf_le_right.trans inf_le_right))

theorem compare {x y : V} {a : Label i} {b : Label j} {u : Slot i} {v : Slot j} {d : B}
    (hx : d ≤ R.event x i a u) (hy : d ≤ R.event y j b v) :
    d ⊓ G.bit x y = d ⊓ D.bit ⟨i,a⟩ ⟨j,b⟩ := by
  rcases lt_trichotomy (entry i) (entry j) with h|h|h
  · exact R.forward h hx hy
  · have e : i = j := Subtype.ext (Ordinal.ToType.mk.symm.injective
      (Subtype.ext (Cardinal.aleph.injective h)))
    subst j
    rw [D.same]
    have sx := hx.trans (inf_le_left.trans inf_le_right)
    have sy := hy.trans (inf_le_left.trans inf_le_right)
    exact (R.chart i).same (u := u) (v := v) (sx.trans inf_le_left) (sy.trans inf_le_left)
      (sx.trans inf_le_right) (sy.trans inf_le_right)
  · rw [G.symm x y,D.symm]
    exact R.forward h hy hx

include R in
theorem place {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ < k) :
    ∃ f, Placed (D.host he hi) G f := by
  choose f tot sub single using fun x => arbitrary_cover_partition (R.available x) (R.full x)
  refine ⟨f,⟨tot,single⟩,?_,?_,?_⟩
  · intro x y a ne
    exact (R.separate x y a ne).mono (sub x a) (sub y a)
  · rintro x y ⟨i,a⟩ ⟨j,b⟩
    apply on_cover (inf_le_left.trans (sub x ⟨i,a⟩))
    intro u c hc hu
    apply on_cover (hc.trans (inf_le_right.trans (sub y ⟨j,b⟩)))
    intro v d hd hv
    exact R.compare (hd.trans hu) hv
  · intro x a
    exact (sub x a).trans (iSup_le fun _ => inf_le_left.trans (inf_le_left.trans inf_le_right))

#print axioms full
#print axioms separate
#print axioms forward
#print axioms compare
#print axioms place
end Plan
#print axioms below_cover
end MixedBV.Plain

namespace MixedBV
open Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name

/-- The first host, before limiting extra neighbors, places every capped guest
in one receiver tuple while retaining the actual degrees as labels. -/
theorem first_universal {P : Type u} [Preorder P] {ρ k : Cardinal.{u}} {α : Ordinal.{u}}
    (hr : ρ.IsSingular) (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ < k) (hk : k < ρ)
    (hs : ∃ a, k = succ a) (mt : MenuTail P ρ (α.card + ℵ₀) k)
    (hu : ∀ i : CardTail ρ k true, ∃ H : Name (PosetRO P),
      UniversalName (ordLabel (entry i).ord) H) (l : Levels ρ) :
    ∃ W : Type u, ∃ H : FirstHost P ρ k W, FirstUniversal H l := by
  obtain ⟨D⟩ := Plain.prepare he hi mt hu
  refine ⟨Plain.Point ρ k,D.host he hi,?_⟩
  intro G cap
  obtain ⟨F⟩ := guest_filter hr ((self_le_add_left _ _).trans hi.le) hk hs cap
  obtain ⟨R⟩ := Plain.plan D F
  exact R.place he hi

#check first_universal
#print axioms first_universal
end MixedBV
end
