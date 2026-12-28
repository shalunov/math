import ExtensionPrefixes1636

/-! A single internal set stores the open complements for every bit
and every closed piece. Openness is proved for arbitrary mixed indices. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
abbrev OpenTable (A : Type) := ℕ → ℕ → Cyl → A

def opens (w : OpenTable A) : Name A :=
  .sup ((ℕ × ℕ) × RealName A × RealName A)
    (fun t => pair (pair (num t.1.1) (num t.1.2)) (pair (real t.2.1) (real t.2.2)))
    (fun t => openValue (w t.1.1 t.1.2) (two t.2.1 t.2.2))

def event (w : OpenTable A) (i j : Name A) (x y : RealName A) :=
  mem (pair (pair i j) (pair (real x) (real y))) (opens w)

theorem event_at (w : OpenTable A) (n m : ℕ) (x y : RealName A) :
    event w (num n) (num m) x y = openValue (w n m) (two x y) := by
  refine le_antisymm (iSup_le fun ⟨⟨i,j⟩,a,b⟩ => ?_)
    (le_iSup_of_le ((n,m),x,y) (le_inf le_rfl reflN))
  change openValue (w i j) (two a b) ⊓ beq (pair (pair (num n) (num m))
    (pair (real x) (real y))) (pair (pair (num i) (num j)) (pair (real a) (real b))) ≤ _
  simp only [canonicalPair_beq_eq]
  by_cases e : n = i
  case neg => rw [num_ne e,bot_inf_eq,bot_inf_eq,inf_bot_eq];exact bot_le
  subst i
  by_cases d : m = j
  case neg => rw [num_ne d,inf_bot_eq,bot_inf_eq,inf_bot_eq];exact bot_le
  subst j
  let p := beq (real x) (real a) ⊓ beq (real y) (real b)
  have he : p ⊓ openValue (w n m) (two x y) = p ⊓ openValue (w n m) (two a b) := by
    apply openValue_ext
    intro k
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact real_eq.mp inf_le_left
    · exact real_eq.mp inf_le_right
  exact (le_inf (inf_le_right.trans inf_le_right) inf_le_left).trans
    (he.ge.trans inf_le_right)

theorem stable_i (w : OpenTable A) (j : Name A) (x y : RealName A) :
    Stable (fun i => event w i j x y) :=
  fun _ _ => member (paired (paired inf_le_left reflN) reflN) inf_le_right
theorem stable_j (w : OpenTable A) (i : Name A) (x y : RealName A) :
    Stable (fun j => event w i j x y) :=
  fun _ _ => member (paired (paired reflN inf_le_left) reflN) inf_le_right

def safe (w : OpenTable A) (i j : Name A) (x y : RealName A) (t : Name A) : A :=
  ⨅ a : RealName A, ⨅ b : RealName A, pref t x a ⇨ pref t y b ⇨ event w i j a b

theorem stable_safe (w : OpenTable A) (i j : Name A) (x y : RealName A) :
    Stable (safe w i j x y) := by
  intro s t
  refine le_iInf fun a => le_iInf fun b => ?_
  exact ((stable_prefix x a).imp ((stable_prefix y b).imp
    (Stable.const (event w i j a b)))).move inf_le_left
      (inf_le_right.trans (iInf_le_of_le a (iInf_le _ b)))

theorem open_bound (w : OpenTable A) (i j : Name A) (x y : RealName A) :
    event w i j x y ≤ ⨆ t : Name A, mem t (omegaName A) ⊓ safe w i j x y t := by
  refine iSup_le fun ⟨⟨n,m⟩,a,b⟩ => ?_
  change openValue (w n m) (two a b) ⊓ beq (pair (pair i j) (pair (real x) (real y)))
    (pair (pair (num n) (num m)) (pair (real a) (real b))) ≤ _
  simp only [canonicalPair_beq_eq]
  let P := beq i (num n) ⊓ beq j (num m) ⊓ (beq (real x) (real a) ⊓ beq (real y) (real b))
  have e : P ⊓ openValue (w n m) (two a b) = P ⊓ openValue (w n m) (two x y) := by
    apply openValue_ext
    intro k
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact real_eq.mp (revN (inf_le_right.trans inf_le_left))
    · exact real_eq.mp (revN (inf_le_right.trans inf_le_right))
  rw [inf_comm,e,openValue,inf_iSup_eq]
  refine iSup_le fun c => le_iSup_of_le (num (lengthOf c)) (le_inf (num_mem _) ?_)
  refine le_iInf fun r => le_iInf fun s => le_himp_iff.mpr (le_himp_iff.mpr ?_)
  let q := P ⊓ (w n m c ⊓ hit c (two x y)) ⊓ pref (num (lengthOf c)) x r ⊓
    pref (num (lengthOf c)) y s
  have hp : q ≤ P := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hc : q ≤ w n m c ⊓ hit c (two x y) := inf_le_left.trans (inf_le_left.trans inf_le_right)
  refine (stable_i w j r s).move (revN (hp.trans (inf_le_left.trans inf_le_left)))
    ((stable_j w (num n) r s).move (revN (hp.trans (inf_le_left.trans inf_le_right))) ?_)
  rw [event_at]
  exact le_iSup_of_le c (le_inf (hc.trans inf_le_left)
    (hit_prefix (hc.trans inf_le_right) (inf_le_left.trans inf_le_right) inf_le_right))

def IsOpenFamily {U : Ultra A} (O : Obj U) : Prop :=
  ∀ i ∈ naturals U, ∀ j ∈ naturals U, ∀ x ∈ reals U, ∀ y ∈ reals U,
    Edge O (opair i j) (opair x y) → ∃ t ∈ naturals U,
      ∀ a ∈ reals U, ∀ b ∈ reals U, matchesTo t x a → matchesTo t y b →
        Edge O (opair i j) (opair a b)

theorem event_obj (w : OpenTable A) (i j : Name A) (x y : RealName A) :
    Edge (obj U (opens w)) (opair (obj U i) (obj U j)) (opair (R U x) (R U y)) ↔
    U.holds (event w i j x y) := by rw [R,R,opair_at,opair_at,edge_obj];rfl

theorem open_family (w : OpenTable A) : IsOpenFamily (obj U (opens w)) := by
  intro i _ j _ x hx y hy he
  obtain ⟨n,rfl⟩ := onto U i
  obtain ⟨m,rfl⟩ := onto U j
  obtain ⟨a,rfl⟩ := (real_chart U).all _ hx
  obtain ⟨b,rfl⟩ := (real_chart U).all _ hy
  have h := U.up (open_bound w n m a b) ((event_obj U w n m a b).mp he)
  obtain ⟨t,ht⟩ := (witness U ((Stable.inside _).and (stable_safe _ _ _ _ _))).mp h
  obtain ⟨ht',hs⟩ := (both U).mp ht
  refine ⟨obj U t,ht',?_⟩
  intro r hr s hss ha hb
  obtain ⟨u,rfl⟩ := (real_chart U).all _ hr
  obtain ⟨v,rfl⟩ := (real_chart U).all _ hss
  have e := U.up (iInf_le_of_le u (iInf_le _ v)) hs
  exact (event_obj U w n m u v).mpr ((implies U).mp ((implies U).mp e
    ((prefix_iff U t a u).mp ha)) ((prefix_iff U t b v).mp hb))

end IU.Model1636.Extension
