import MBV.FilLocalMenus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2400000
noncomputable section
universe u
namespace MixedBV.LocalLists
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P W : Type u} [Preorder P] {ρ k θ b : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "S" => DeltaCount.Stage

abbrev Label (i : CardTail ρ k true) := S (entry i)
abbrev Token (W : Type u) (i : CardTail ρ k true) := W × Option (Label i)
abbrev Rank (θ : Cardinal.{u}) (i : CardTail ρ k true) := CardTail (entry i) θ false
abbrev bound (θ : Cardinal.{u}) (H : FirstHost P ρ k W) (x : W) := max θ (H.val x)

def alphabet (H : FirstHost P ρ k W) (θ : Cardinal.{u}) (i : CardTail ρ k true)
    (r : Rank θ i) : Set (Token W i) :=
  {p | H.lvl p.1 ≤ entry i ∧ (p.2.isSome → H.node p.1 = i ∧ bound θ H p.1 < entry r)}

structure Data (H : FirstHost P ρ k W) (θ : Cardinal.{u}) (i : CardTail ρ k true) where
  inf : ℵ₀ ≤ θ
  lt : θ < entry i
  z : Label i
  v : VectorBank P (Rank θ i) (entry i)
  bank : ∀ r : Rank θ i, Catalog P (Token W i) θ (entry r) (entry i) (alphabet H θ i r)

variable {H : FirstHost P ρ k W} {i : CardTail ρ k true}
local notation "R" => Rank θ i
local notation "V" => Label i
local notation "T" => Token W i

theorem prepare {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ < k)
    (mt : MenuTail P ρ (α.card + ℵ₀) k) (H : FirstHost P ρ k W) (i : CardTail ρ k true) :
    Nonempty (Data H (α.card + ℵ₀) i) := by
  let t := α.card + ℵ₀
  have infb : ℵ₀ ≤ entry i := aleph0_le_aleph _
  have small : #(Rank t i) ≤ t := by
    have h : i.val.toOrd.val < α := aleph_lt_aleph.mp (i.property.2.1.trans_eq he.symm)
    exact (tail_size (ρ := entry i) (α := i.val.toOrd.val) rfl).trans
      (add_le_add (Ordinal.card_le_card h.le) le_rfl)
  have ne : Nonempty (Label i) :=
    mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le infb).ne')
  obtain ⟨_,menus,vec⟩ := mt _ i.property.1 i.property.2.1 (i.property.2.2 rfl)
  obtain ⟨v⟩ := vector_bank infb (vec _ _ small (mk_ord_toType _).le ne)
  refine ⟨self_le_add_left _ _, hi.trans_le i.property.1, Classical.choice ne, v, fun r =>
    Classical.choice (catalog menus r.property.1 r.property.2.1.le (alphabet H t i r) ?_)⟩
  let f (p : alphabet H t i r) : {x // H.lvl x ≤ entry i} × Option (Label i) :=
    (⟨p.val.1,p.property.1⟩,p.val.2)
  have inj : Function.Injective f := fun _ _ e => Subtype.ext
    (congrArg (fun p : {x // H.lvl x ≤ entry i} × Option (Label i) => (p.1.val,p.2)) e)
  apply (mk_le_of_injective inj).trans
  simp only [mk_prod,Cardinal.lift_id,mk_option,Label,mk_ord_toType]
  exact (mul_le_mul' (H.small _ i.property.1)
    (Cardinal.add_le_of_le infb le_rfl (one_le_aleph0.trans infb))).trans_eq
      ((mul_eq_max infb infb).trans (max_self _))

def matchRows (f g : R → V → B) (L : R → Prop) : B :=
  ⨅ s, ⨅ _ : L s, ⨅ n, (f s n ⇨ g s n) ⊓ (g s n ⇨ f s n)

theorem matches_iff {f g : R → V → B} {L : R → Prop} {c : B} :
    c ≤ matchRows f g L ↔ ∀ s, L s → ∀ n, c ⊓ f s n = c ⊓ g s n := by
  constructor
  · intro h s hs n
    have l := ((h.trans (iInf_le _ s)).trans (iInf_le _ hs)).trans (iInf_le _ n)
    exact le_antisymm (le_inf inf_le_left (le_himp_iff.mp (l.trans inf_le_left)))
      (le_inf inf_le_left (le_himp_iff.mp (l.trans inf_le_right)))
  · intro h
    exact le_iInf fun s => le_iInf fun hs => le_iInf fun n =>
      le_inf (le_himp_iff.mpr ((h s hs n).le.trans inf_le_right))
        (le_himp_iff.mpr ((h s hs n).ge.trans inf_le_right))

namespace Data
variable (d : Data H θ i)

def pad (n : V) : B := if n = d.z then ⊤ else ⊥

def valid (x : W) (l : V) : B :=
  d.v.canonical l ⊓ matchRows (d.v.table l) (fun _ => d.pad)
    (fun s => entry s < bound θ H x)

def menu (r : R) (j : V) (p : T) : B :=
  ⨆ n, d.v.table j r n ⊓ (d.bank r).offer n p

/-- On equal entries every shared list position must agree. -/
def common (r : R) (j : V) (y : W) (l : V) : B :=
  d.valid y l ⊓ matchRows (d.v.table l) (d.v.table j)
    (fun s => entry r ≤ entry s ∧ bound θ H y ≤ entry s)

/-- The address is plain above the cut. Below it the second sort records
the earlier part of the list, padded by the default row after the cut. -/
def address (r : R) (y : W) (l : V) : Option V → B
  | none => if entry r ≤ bound θ H y then ⊤ else ⊥
  | some t => if bound θ H y < entry r then
      d.v.canonical t ⊓ matchRows (d.v.table t)
        (fun s => if entry s < entry r then d.v.table l s else d.pad) (fun _ => True)
    else ⊥

def witness (r : R) (j : V) (p q : T) : B :=
  if p.1 = q.1 then d.menu r j p ⊓ d.menu r j (q.1,none) ⊓
    (match q.2 with
    | none => if H.lvl q.1 < entry i ∧ p.2 = none then ⊤ else ⊥
    | some l => if H.node q.1 = i then d.common r j q.1 l ⊓ d.address r q.1 l p.2 else ⊥)
  else ⊥

def atRank (r : R) (j : V) (q : T) : B :=
  ⨆ p, d.witness r j p q

def first (x : W) (h : bound θ H x < entry i) : R :=
  Classical.choose (tail_hit (s := false) (d.inf.trans (le_max_left _ _)) (le_max_left _ _) h
    (by simp))

theorem first_eq (x : W) (h : bound θ H x < entry i) :
    entry (d.first x h) = bound θ H x :=
  Classical.choose_spec (tail_hit (s := false) (d.inf.trans (le_max_left _ _)) (le_max_left _ _) h
    (by simp))

def allow (x : W) (j : V) (q : T) : B :=
  if h : bound θ H x < entry i then d.atRank (d.first x h) j q else ⊤

theorem single (x : W) (high : entry i ≤ H.val x) (j l : V) (ne : j ≠ l) :
    Disjoint (d.valid x j) (d.valid x l) := by
  rw [disjoint_iff_inf_le]
  apply le_of_eq
  apply d.v.unique j l _ (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) _ ne
  intro s n
  have hs : entry s < bound θ H x :=
    s.property.2.1.trans_le (high.trans (le_max_right _ _))
  let c := d.valid x j ⊓ d.valid x l
  have row (m : V) (hm : c ≤ d.valid x m) :=
    matches_iff.mp (hm.trans inf_le_right) s hs n
  exact (row j inf_le_left).trans (row l inf_le_right).symm

theorem unique_copy (r : R) (j : V) (y : W) (l m : V) (ne : l ≠ m) (c : B)
    (hl : c ≤ d.common r j y l) (hm : c ≤ d.common r j y m)
    (early : bound θ H y < entry r →
      ∀ s : R, entry s < entry r → ∀ n, c ⊓ d.v.table l s n = c ⊓ d.v.table m s n) :
    c = ⊥ := by
  apply d.v.unique l m c ((hl.trans inf_le_left).trans inf_le_left)
    ((hm.trans inf_le_left).trans inf_le_left) _ ne
  intro s n
  rcases lt_or_ge (entry s) (bound θ H y) with h|h
  · have a (u : V) (hu : c ≤ d.common r j y u) :=
      matches_iff.mp ((hu.trans inf_le_left).trans inf_le_right) s h n
    exact (a l hl).trans (a m hm).symm
  rcases lt_or_ge (entry s) (entry r) with h'|h'
  · exact early (h.trans_lt h') s h' n
  have a (u : V) (hu : c ≤ d.common r j y u) :=
    matches_iff.mp (hu.trans inf_le_right) s ⟨h',h⟩ n
  exact (a l hl).trans (a m hm).symm

theorem same_address (r : R) (j : V) (y : W) (l m : V) (ne : l ≠ m) (o : Option V) :
    Disjoint (d.common r j y l ⊓ d.address r y l o)
      (d.common r j y m ⊓ d.address r y m o) := by
  rw [disjoint_iff_inf_le]
  let c := d.common r j y l ⊓ d.address r y l o ⊓
    (d.common r j y m ⊓ d.address r y m o)
  have cl : c ≤ d.address r y l o := inf_le_left.trans inf_le_right
  have cm : c ≤ d.address r y m o := inf_le_right.trans inf_le_right
  apply le_of_eq
  apply d.unique_copy r j y l m ne c (inf_le_left.trans inf_le_left)
    (inf_le_right.trans inf_le_left)
  intro h s hs n
  have lc := cl
  have mc := cm
  clear cl cm
  cases o with
  | none =>
    simp only [address,ite_eq_right h.not_ge] at lc
    exact ((inf_le_left.trans lc).trans bot_le).antisymm ((inf_le_left.trans lc).trans bot_le)
  | some t =>
    simp only [address,ite_eq_left h] at lc mc
    have l' := matches_iff.mp (lc.trans inf_le_right) s trivial n
    have m' := matches_iff.mp (mc.trans inf_le_right) s trivial n
    rw [ite_eq_left hs] at l' m'
    exact l'.symm.trans m'

theorem small (x : W) (low : H.val x < entry i) (j : V) :
    ShortMenu (bound θ H x) (d.allow x j) := by
  have h := max_lt d.lt low
  let r := d.first x h
  have eq : d.allow x j = d.atRank r j := by
    funext q
    exact dite_eq_left h
  rw [eq,← d.first_eq x h]
  refine tagged (aleph0_le_aleph _) (mix (d.bank r).small (d.v.table j r) ((d.v.rows j).2 r))
    _ (fun q => q.2.isSome) (d.witness r j) (fun _ => rfl) ?_ ?_
  · intro p q
    unfold witness
    split
    · exact inf_le_left.trans inf_le_left
    exact bot_le
  · rintro ⟨z,o⟩ ⟨y,a⟩ ⟨w,t⟩ he hn
    by_cases hy : z = y
    swap
    · simp [witness,hy]
    subst y
    by_cases hw : z = w
    swap
    · simp [witness,hw]
    subst w
    cases a <;> cases t <;> simp at he hn
    rename_i l m
    by_cases hz : H.node z = i
    · simp only [witness,ite_eq_left hz]
      exact (d.same_address r j z l m hn o).mono inf_le_right inf_le_right
    simp [witness,hz]

theorem plain_member (r : R) (j : V) (q : T) :
    d.atRank r j q ≤ d.menu r j (q.1,none) := by
  apply iSup_le
  intro p
  unfold witness
  split
  · exact inf_le_left.trans inf_le_right
  exact bot_le

theorem common_member (r : R) (j : V) (y : W) (l : V) :
    d.atRank r j (y,some l) ≤ d.common r j y l := by
  apply iSup_le
  intro p
  by_cases h : p.1 = y ∧ H.node y = i
  · simp only [witness,ite_eq_left h.1,ite_eq_left h.2]
    exact inf_le_right.trans inf_le_left
  by_cases h' : p.1 = y
  · simp [witness,h',show H.node y ≠ i from fun hy => h ⟨h',hy⟩]
  simp [witness,h']

theorem bottom (x : W) (low : H.val x < θ) (j : V) (y : W) (l m : V) (ne : l ≠ m) :
    Disjoint (d.allow x j (y,some l)) (d.allow x j (y,some m)) := by
  have h := max_lt d.lt (low.trans d.lt)
  let r := d.first x h
  have hθ : entry r = θ := (d.first_eq x h).trans (max_eq_left low.le)
  unfold allow
  rw [dite_eq_left h,dite_eq_left h,disjoint_iff_inf_le]
  exact (d.unique_copy r j y l m ne _
    (inf_le_left.trans (d.common_member r j y l))
    (inf_le_right.trans (d.common_member r j y m))
    (fun early => (early.not_ge (hθ.le.trans (le_max_left _ _))).elim)).le

end Data

#print axioms alphabet
#print axioms Data
#print axioms prepare
#print axioms matchRows
#print axioms matches_iff
#print axioms Data.pad
#print axioms Data.valid
#print axioms Data.menu
#print axioms Data.common
#print axioms Data.address
#print axioms Data.witness
#print axioms Data.atRank
#print axioms Data.first
#print axioms Data.first_eq
#print axioms Data.allow
#print axioms Data.single
#print axioms Data.unique_copy
#print axioms Data.same_address
#print axioms Data.small
#print axioms Data.plain_member
#print axioms Data.common_member
#print axioms Data.bottom
end MixedBV.LocalLists
end
