import ExtensionDecoder1636

/-! The interpreted order on the natural-number roster and finite
initial segments. Equality below an internal bound quantifies over
all internal indices. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {p : A}
def num (i : ℕ) : Name A := check (Raw.label (ULift.up i : NatIndex))
def omegaName (A : Type) [CompleteBooleanAlgebra A] : Name A := check (roster NatIndex)
theorem num_mem (i : ℕ) : p ≤ mem (num i) (omegaName A) :=
  le_top.trans (entry_mem (omegaName A) (ULift.up i))
theorem num_ne {i j : ℕ} (h : i ≠ j) : beq (num i : Name A) (num j) = ⊥ := by
  rw [num,num,check_beq,ite_eq_right]
  exact fun he => h (congrArg ULift.down (Raw.label_inj _ _ he))

theorem bit_num (x : RealName A) (i : ℕ) : mem (num i) (real x) = x i :=
  bits_subset (fun k : NatIndex => x k.down) (ULift.up i)

theorem forall_nat {Q : Obj U → Prop} {f : Name A → A} (h : Stable f)
    (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    (∀ x ∈ naturals U, Q x) ↔ U.holds (⨅ i : ℕ, f (num i)) := by
  rw [naturals,basis,forall_mem U _ h e]
  change U.holds (⨅ i : NatIndex, ⊤ ⇨ f (num i.down)) ↔ _
  simp only [top_himp]
  exact iff_of_eq (congrArg U.holds (le_antisymm
    (le_iInf fun i => iInf_le _ (ULift.up i)) (le_iInf fun i => iInf_le _ i.down)))

theorem exists_nat {Q : Obj U → Prop} {f : Name A → A} (h : Stable f)
    (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    (∃ x ∈ naturals U, Q x) ↔ U.holds (⨆ i : ℕ, f (num i)) := by
  rw [naturals,basis,exists_mem U _ h e]
  change U.holds (⨆ i : NatIndex, ⊤ ⊓ f (num i.down)) ↔ _
  simp only [top_inf_eq]
  exact iff_of_eq (congrArg U.holds (le_antisymm
    (iSup_le fun i => le_iSup (fun k => f (num k)) i.down) (iSup_le fun i => le_iSup (fun k : NatIndex => f (num k.down)) (ULift.up i))))

def ltName (A : Type) [CompleteBooleanAlgebra A] : Name A :=
  listName (fun i : {t : ℕ × ℕ // t.1 < t.2} => pair (num i.val.1) (num i.val.2))

def before {U : Ultra A} (i j : Obj U) := Edge (obj U (ltName A)) i j
theorem before_num {i n : ℕ} (h : i < n) :
    p ≤ mem (pair (num i) (num n)) (ltName A) := by
  rw [ltName,list_mem]
  exact le_iSup_of_le ⟨(i,n),h⟩ reflN

def iffB (p q : A) := (p ⇨ q) ⊓ (q ⇨ p)
theorem iff_at {x y : A} : U.holds (iffB x y) ↔ (U.holds x ↔ U.holds y) := by
  rw [iffB,both,implies,implies];tauto

theorem Stable.iffB {f g : Name A → A} (h : Stable f) (k : Stable g) :
    Stable (fun x => Extension.iffB (f x) (g x)) := (h.imp k).and (k.imp h)

def matchesTo {U : Ultra A} (t a b : Obj U) : Prop :=
  ∀ i ∈ naturals U, before i t → (i ∈ a ↔ i ∈ b)

def pref (t : Name A) (x y : RealName A) : A :=
  ⨅ i : ℕ, mem (pair (num i) t) (ltName A) ⇨ iffB (x i) (y i)

theorem prefix_iff (t : Name A) (x y : RealName A) :
    matchesTo (obj U t) (R U x) (R U y) ↔ U.holds (pref t x y) := by
  have hs := (stable_edge' (ltName A) t).imp
    ((Stable.inside (real x)).iffB (Stable.inside (real y)))
  rw [matchesTo,forall_nat U hs (Q := fun i => before i (obj U t) → (i ∈ R U x ↔ i ∈ R U y))
    (fun z => by rw [before,edge_obj,implies,iff_at,R,R,mem_obj,mem_obj])]
  simp only [bit_num,pref]

theorem stable_prefix (x y : RealName A) : Stable (fun t => pref t x y) :=
  Stable.all (f := fun i t => mem (pair (num i) t) (ltName A) ⇨ iffB (x i) (y i))
    fun i => (stable_edge _ (num i)).imp (Stable.const _)

theorem prefix_below {x y : RealName A} {n i : ℕ} (h : p ≤ pref (num n) x y)
    (hi : i < n) : p ⊓ x i = p ⊓ y i :=
  (ShelahActual.equivBool_context ..).mp
    ((le_inf (h.trans (iInf_le _ i)) (before_num hi)).trans himp_inf_le)

abbrev Cyl := Cylinder (Fin 2)
def lengthOf (c : Cyl) := c.sup (fun z => z.2.1) + 1

theorem hit_prefix {x y a b : RealName A} {c : Cyl} (h : p ≤ hit c (two x y))
    (hx : p ≤ pref (num (lengthOf c)) x a) (hy : p ≤ pref (num (lengthOf c)) y b) :
    p ≤ hit c (two a b) := by
  refine le_iInf fun i => ?_
  obtain ⟨⟨k,n,z⟩,hi⟩ := i
  have hn : n < lengthOf c := Nat.lt_succ_of_le (Finset.le_sup (f := fun z => z.2.1) hi)
  have he : p ⊓ two x y k n = p ⊓ two a b k n := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact prefix_below hx hn
    · exact prefix_below hy hn
  have e : p ≤ lit (two x y k n) z := h.trans (iInf_le _ (⟨(k,n,z),hi⟩ : c))
  change p ≤ lit (two a b k n) z
  cases z
  · have hh : p ⊓ (two x y k n)ᶜ = p ⊓ (two a b k n)ᶜ := by
      simpa only [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq] using
        congrArg (fun v : A => p ⊓ vᶜ) he
    exact (le_inf le_rfl e).trans (hh.le.trans inf_le_right)
  · exact (le_inf le_rfl e).trans (he.le.trans inf_le_right)

end IU.Model1636.Extension
