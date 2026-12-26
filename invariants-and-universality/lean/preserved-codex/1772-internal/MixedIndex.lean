import IU1772Complete

/-! Arbitrary W-name domains. A partial enumeration is derived from the
actual graph of an injection, including when the index set itself changes.
All joins and witnesses stay in the given regular open algebra. -/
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


theorem selectTwo (D : N → N → B)
    (ext : ∀ (x y z w : N) (a : B), a ≤ D x y → a ≤ beq z x → a ≤ beq w y → a ≤ D z w) :
    ∃ z w, (⨆ x, ⨆ y, D x y) ≤ D z w := by
  classical
  let s := ⨆ x, ⨆ y, D x y
  let A (p : P) := ∃ x y, condition p ⊓ s ≤ D x y
  have dense : SparseNames.DenseBelow A := by
    intro p
    have ht : condition p ≤ ⨆ x, ⨆ y, (D x y ⊔ sᶜ) := by
      have he : s ⊔ sᶜ ≤ ⨆ x, ⨆ y, (D x y ⊔ sᶜ) := by
        refine sup_le (iSup_le fun x => iSup_le fun y => ?_) ?_
        · exact le_iSup_of_le x (le_iSup_of_le y le_sup_left)
        · exact le_iSup_of_le empty (le_iSup_of_le empty le_sup_right)
      exact le_top.trans ((sup_compl_eq_top).ge.trans he)
    obtain ⟨q,hq,x,hx⟩ := condition_choose ht
    obtain ⟨t,htq,y,hy⟩ := condition_choose hx
    refine ⟨t,htq.trans hq,x,y,?_⟩
    apply (inf_le_inf hy le_rfl).trans
    rw [inf_sup_right,compl_inf_self,sup_bot_eq]
    exact inf_le_left
  obtain ⟨C,h,full,apart,_⟩ := GlobalCover.partition A dense
  unfold A at h
  choose X Y ok using h
  refine ⟨mix (fun i : C => condition i.val) X,mix (fun i : C => condition i.val) Y,?_⟩
  change s ≤ _
  rw [← top_inf_eq s,← full,iSup_inf_eq]
  exact iSup_le fun i => ext _ _ _ _ _ (ok i)
    (inf_le_left.trans (mix_at _ X apart i)) (inf_le_left.trans (mix_at _ Y apart i))

structure ListOn (J : Type u) (d : B) (U : N) where
  val : J → N
  live : J → B
  bound : ∀ j, live j ≤ d
  exactMem : ∀ x, d ⊓ mem x U = ⨆ j, live j ⊓ beq x (val j)
  sep : ∀ i j, i ≠ j → live i ⊓ live j ⊓ beq (val i) (val j) ≤ ⊥

variable {U T : Name (PosetRO P)}

theorem ListOn.member (e : ListOn (P := P) J d U) (j : J) : e.live j ≤ mem (e.val j) U := by
  have h : e.live j ≤ d ⊓ mem (e.val j) U := by
    rw [e.exactMem]
    exact le_iSup_of_le j (by rw [beq_refl,inf_top_eq])
  exact h.trans inf_le_right

/-- The graph of the indexing injection is a name. Only its restriction
to U and the checked labels is used. Totality, uniqueness and injectivity
are evaluated on arbitrary names. -/
structure Injection (d : B) (U T : N) (lab : J → PSet.{u}) : Prop where
  total : ∀ x : N, d ⊓ mem x U ≤ ⨆ j, mem (pair x (check (lab j))) T
  single : ∀ (x : N) i j, i ≠ j →
    d ⊓ mem x U ⊓ mem (pair x (check (lab i))) T ⊓ mem (pair x (check (lab j))) T ≤ ⊥
  mono : ∀ i (x y : N), d ⊓ mem x U ⊓ mem (pair x (check (lab i))) T ⊓
    (d ⊓ mem y U ⊓ mem (pair y (check (lab i))) T) ≤ beq x y

theorem Injection.list {lab : J → PSet.{u}} (h : Injection (P := P) d U T lab) :
    Nonempty (ListOn (P := P) J d U) := by
  let F (j : J) (x : N) := d ⊓ mem x U ⊓ mem (pair x (check (lab j))) T
  let a (j : J) := ⨆ x, F j x
  have step (j : J) (x z : N) (b : B) (hx : b ≤ F j x) (ez : b ≤ beq z x) :
      b ≤ F j z := by
    have e := ez.trans (beq_symm _ _).le
    refine le_inf (le_inf (hx.trans (inf_le_left.trans inf_le_left)) ?_) ?_
    · exact (le_inf e (hx.trans (inf_le_left.trans inf_le_right))).trans (mem_congr_item _ _ _)
    · have w : b ≤ beq (check (lab j)) (check (lab j)) := by rw [beq_refl]; exact le_top
      exact (le_inf (pair_congr e w) (hx.trans inf_le_right)).trans (mem_congr_item _ _ _)
  have hit (j : J) : ∃ z, a j ≤ F j z := by
    obtain ⟨z,_,hz⟩ := selectTwo (fun x _ => F j x) (fun x _ z _ b hx he _ => step j x z b hx he)
    exact ⟨z,iSup_le fun x => (le_iSup_of_le x (le_iSup (fun _ : N => F j x) empty)).trans hz⟩
  choose f hf using hit
  have bd (j : J) : a j ≤ d := (hf j).trans (inf_le_left.trans inf_le_left)
  refine ⟨f,a,bd,?_,?_⟩
  · intro x
    apply le_antisymm
    · apply (le_inf le_rfl (h.total x)).trans
      rw [inf_iSup_eq]
      exact iSup_mono fun j => le_inf (le_iSup (F j) x)
        ((le_inf le_rfl ((le_iSup (F j) x).trans (hf j))).trans (h.mono j x (f j)))
    · exact iSup_le fun j => (step j (f j) x _ (inf_le_left.trans (hf j)) inf_le_right).trans inf_le_left
  · intro i j ne
    have e := step j (f j) (f i) (a i ⊓ a j ⊓ beq (f i) (f j))
      (inf_le_left.trans (inf_le_right.trans (hf j))) inf_le_right
    exact (le_inf (inf_le_left.trans (inf_le_left.trans (hf i))) (e.trans inf_le_right)).trans
      (h.single _ i j ne)

def checkedList (lab : J → PSet.{u}) (hl : ∀ i j, PSet.Equiv (lab i) (lab j) → i = j)
    (d : B) : ListOn J d (check (ProofRoster J lab)) where
  val i := check (lab i)
  live _ := d
  bound _ := le_rfl
  exactMem x := by rw [roster_at,inf_iSup_eq]
  sep i j ne := by rw [check_beq,ite_eq_right (fun e => ne (hl i j e)),inf_bot_eq]

end MixedBV.Internal
end
