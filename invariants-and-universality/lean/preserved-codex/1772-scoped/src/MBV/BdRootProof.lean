import MBV.BdRootChoose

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

/-- An oriented edge extends a simple path outward from its selected root. -/
def Extends (G : BooleanSimpleGraph B V) (x y : V) (c : B) : Prop :=
  c ≤ G.bit x y ∧ ∃ r T, c ≤ root G r ∧ Path G c r x T ∧ y ∉ T

theorem Extends.restrict (h : Extends G x y c) (le : d ≤ c) : Extends G x y d := by
  obtain ⟨e,s,U,hs,p,out⟩ := h
  exact ⟨le.trans e,s,U,le.trans hs,p.restrict le,out⟩

def down (G : BooleanSimpleGraph B V) (x y : V) : B :=
  ⨆ t : {d : B // Extends G x y d}, t.val

theorem Extends.le (h : Extends G x y c) : c ≤ down G x y :=
  le_iSup (fun t : {d : B // Extends G x y d} => t.val) ⟨c,h⟩

theorem disjoint_on {u v : V}
    (h : ∀ c, (¬c ≤ ⊥) → Extends G x y c → Extends G u v c → c ≤ ⊥) :
    Disjoint (down G x y) (down G u v) := by
  apply disjoint_iff_inf_le.mpr
  unfold down
  rw [iSup_inf_eq]
  refine iSup_le fun a => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun b => ?_
  by_contra nz
  exact nz (h _ nz (a.property.restrict inf_le_left) (b.property.restrict inf_le_right))

theorem edges (G : BooleanSimpleGraph B V) (x y : V) :
    G.bit x y = down G x y ⊔ down G y x := by
  apply le_antisymm
  · apply by_root G x
    intro c r T e hr p
    rcases eq_or_ne y x with rfl|ne
    · exact (e.trans_eq (G.loopless _)).trans bot_le
    by_cases h : y ∈ T
    · obtain ⟨S,q,out⟩ := p.before h ne
      have a : Extends G y x c := ⟨e.trans_eq (G.symm x y),r,S,hr,q,out⟩
      exact a.le.trans le_sup_right
    · have a : Extends G x y c := ⟨e,r,T,hr,p,h⟩
      exact a.le.trans le_sup_left
  · exact sup_le (iSup_le fun t => t.property.1)
      (iSup_le fun t => t.property.1.trans_eq (G.symm _ _))

theorem first (G : BooleanSimpleGraph B V) (x y : V) : Disjoint (root G y) (down G x y) := by
  apply disjoint_iff_inf_le.mpr
  unfold down
  rw [inf_iSup_eq]
  refine iSup_le fun t => ?_
  by_contra nz
  obtain ⟨e,r,T,h,p,out⟩ := t.property.restrict (inf_le_right : root G y ⊓ t.val ≤ t.val)
  have eq := same_root (p.next out e) h inf_le_left nz
  exact out (eq ▸ p.source)

theorem one (ac : Acyclic G ⊤) (x y z : V) (ne : x ≠ y) :
    Disjoint (down G x z) (down G y z) := by
  apply disjoint_on
  rintro c nz ⟨e,r,S,hr,p,a⟩ ⟨f,s,U,hs,q,b⟩
  have eq := common_root (p.next a e) (q.next b f) hr hs nz
  subst s
  exact no_fork ac p q a b ne e f

theorem rev (ac : Acyclic G ⊤) (x y : V) :
    Disjoint (down G x y) (down G y x) := by
  apply disjoint_on
  rintro c nz ⟨e,r,S,hr,p,a⟩ ⟨f,s,U,hs,q,b⟩
  have eq := common_root (p.next a e) q hr hs nz
  subst s
  exact no_reversal ac p q a b f

theorem reach (G : BooleanSimpleGraph B V) (D : V → B) (start : ∀ x, root G x ≤ D x)
    (step : ∀ x y, D x ⊓ down G x y ≤ D y) (x : V) : D x = ⊤ := by
  apply top_unique
  apply by_root G x
  intro d r T _ hr p
  induction p with
  | start => exact hr.trans (start r)
  | @next v w S path out edge ih =>
    have a : Extends G v w d := ⟨edge,r,S,hr,path,out⟩
    exact (le_inf ih a.le).trans (step v w)

#print axioms Extends.restrict
#print axioms Extends.le
#print axioms disjoint_on
#print axioms edges
#print axioms first
#print axioms one
#print axioms rev
#print axioms reach
end MixedBV.Wood.Orientation

namespace MixedBV.Wood
open EastonGround

/-- Orient every Boolean forest from the least connected vertex of each
component, allowing the roots and the finite paths to vary by piece. -/
theorem rooted {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
    {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
    (ac : Acyclic G ⊤) : Nonempty (Rooted G) :=
  ⟨⟨Orientation.down G,Orientation.root G,Orientation.edges G,Orientation.one ac,
    Orientation.first G,Orientation.rev ac,Orientation.reach G⟩⟩

#check rooted
#print axioms rooted
end MixedBV.Wood
end
