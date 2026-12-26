import MixedIndex

/-! A family is an internal function into ordered pairs of names.
Evaluation uses arbitrary name arguments. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}

variable {U T : Name (PosetRO P)}

def ListOn.pack (e : ListOn J d U) (z : J → N) : N :=
  .sup J (fun j => pair (e.val j) (z j)) e.live

theorem ListOn.read (e : ListOn J d U) (z : J → N) (x y : N) :
    mem (pair x y) (e.pack z) = ⨆ j, e.live j ⊓ beq x (e.val j) ⊓ beq y (z j) := by
  change (⨆ j, e.live j ⊓ beq (pair x y) (pair (e.val j) (z j))) = _
  simp only [canonicalPair_beq_eq,inf_assoc]

theorem ListOn.inject (e : ListOn J d U) (lab : J → PSet.{u})
    (hl : ∀ i j, PSet.Equiv (lab i) (lab j) → i = j) :
    Injection d U (e.pack (fun j => check (lab j))) lab := by
  have lookup (x : N) (i : J) :
      mem (pair x (check (lab i))) (e.pack (fun j => check (lab j))) =
        e.live i ⊓ beq x (e.val i) := by
    rw [e.read]
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
    · rcases eq_or_ne i j with rfl|ne
      · exact inf_le_left
      · rw [check_beq,ite_eq_right (fun h => ne (hl i j h)),inf_bot_eq]
        exact bot_le
    · rw [beq_refl,inf_top_eq]
  constructor
  · intro x
    simp only [lookup,e.exactMem,le_refl]
  · intro x i j ne
    rw [lookup,lookup]
    have aux : beq x (e.val i) ⊓ beq x (e.val j) ≤ beq (e.val i) (e.val j) := by
      rw [beq_symm x (e.val i)]
      exact beq_trans _ _ _
    exact (le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_left)) ((le_inf
        (inf_le_left.trans (inf_le_right.trans inf_le_right))
        (inf_le_right.trans inf_le_right)).trans aux)).trans (e.sep i j ne)
  · intro i x y
    rw [lookup,lookup,beq_symm y (e.val i)]
    exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans (beq_trans _ _ _)

theorem size_iff (d : B) (U : N) (lab : J → PSet.{u})
    (hl : ∀ i j, PSet.Equiv (lab i) (lab j) → i = j) :
    (∃ T : N, Injection d U T lab) ↔ Nonempty (ListOn J d U) :=
  ⟨fun ⟨_,h⟩ => h.list,fun ⟨e⟩ => ⟨_,e.inject lab hl⟩⟩

structure FunctionOn (d : B) (U T : N) : Prop where
  total : ∀ x : N, d ⊓ mem x U ≤ ⨆ v : N, ⨆ g : N, mem (pair x (pair v g)) T
  single : ∀ x z w : N, d ⊓ mem x U ⊓ mem (pair x z) T ⊓ mem (pair x w) T ≤ beq z w

theorem ListOn.functionOn (e : ListOn J d U) (v g : J → N) :
    FunctionOn d U (e.pack (fun j => pair (v j) (g j))) := by
  constructor
  · intro x
    rw [e.exactMem]
    apply iSup_le
    intro j
    apply le_iSup_of_le (v j)
    apply le_iSup_of_le (g j)
    rw [e.read]
    exact le_iSup_of_le j (by rw [beq_refl,inf_top_eq])
  · intro x z w
    rw [e.read,e.read,inf_iSup_eq (d ⊓ mem x U),iSup_inf_eq]
    apply iSup_le
    intro i
    rw [inf_iSup_eq]
    apply iSup_le
    intro j
    rcases eq_or_ne i j with rfl|ne
    · exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
        (inf_le_right.trans (inf_le_right.trans (beq_symm _ _).le))).trans
        (beq_trans z (pair (v i) (g i)) w)
    · have eij := e.sep i j ne
      apply le_trans _ (bot_le (a := beq z w))
      apply le_trans _ eij
      refine le_inf (le_inf ?_ ?_) ((le_inf ?_ ?_).trans (beq_trans _ x _))
      · exact inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
      · exact inf_le_right.trans (inf_le_left.trans inf_le_left)
      · exact inf_le_left.trans (inf_le_right.trans
          (inf_le_left.trans (inf_le_right.trans (beq_symm _ _).le)))
      · exact inf_le_right.trans (inf_le_left.trans inf_le_right)

theorem FunctionOn.normalize (h : FunctionOn d U T) (e : ListOn J d U) :
    ∃ v g : J → N, (∀ i, e.live i ≤ mem (pair (e.val i) (pair (v i) (g i))) T) ∧
      ∀ x z : N, d ⊓ mem x U ⊓ mem (pair x z) T =
        ⨆ i, e.live i ⊓ beq x (e.val i) ⊓ beq z (pair (v i) (g i)) := by
  have hit (i : J) : ∃ v g : N, e.live i ≤ mem (pair (e.val i) (pair v g)) T := by
    obtain ⟨v,g,hg⟩ := selectTwo (fun v g => mem (pair (e.val i) (pair v g)) T)
      (fun x y z w a hx hz hw => by
        have k : a ≤ beq (e.val i) (e.val i) := by rw [beq_refl]; exact le_top
        exact (le_inf (pair_congr k (pair_congr (hz.trans (beq_symm _ _).le)
          (hw.trans (beq_symm _ _).le))) hx).trans (mem_congr_item _ _ _))
    exact ⟨v,g,((le_inf (e.bound i) (e.member i)).trans (h.total _)).trans hg⟩
  choose v g hvg using hit
  refine ⟨v,g,hvg,?_⟩
  intro x z
  have step (i : J) : e.live i ⊓ beq x (e.val i) ≤ mem (pair x (pair (v i) (g i))) T := by
    have k : (⊤ : B) ≤ beq (pair (v i) (g i)) (pair (v i) (g i)) := (beq_refl _).ge
    exact (le_inf (pair_congr (inf_le_right.trans (beq_symm _ _).le) (le_top.trans k))
      (inf_le_left.trans (hvg i))).trans (mem_congr_item _ _ _)
  have inU (i : J) : e.live i ⊓ beq x (e.val i) ≤ d ⊓ mem x U :=
    (le_iSup (fun j => e.live j ⊓ beq x (e.val j)) i).trans (e.exactMem x).ge
  rw [e.exactMem,iSup_inf_eq]
  apply iSup_congr
  intro i
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · exact (le_inf (inf_le_inf (inU i) le_rfl) (inf_le_left.trans (step i))).trans (h.single _ _ _)
  · have k : (⊤ : B) ≤ beq x x := (beq_refl _).ge
    exact (le_inf (pair_congr (le_top.trans k) (inf_le_right.trans (beq_symm _ _).le))
      (inf_le_left.trans (step i))).trans (mem_congr_item _ _ _)

end MixedBV.Internal
end
