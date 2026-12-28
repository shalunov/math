import CheckBounds1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {G : Set P.Conditions} (g : Generic P G)
  {x y a b c t T : ZFSet.{u}}


theorem ordinal_common (h : OrdinalSet x) (k : OrdinalSet y) (n : ¬x ⊆ y) :
    ∃ t ∈ x, ∀ r, r ∈ t ↔ r ∈ x ∧ r ∈ y := by
  have e : ∃ t ∈ x, t ∉ y := by
    by_contra w
    exact n (fun t i => Classical.byContradiction fun z => w ⟨t,i,z⟩)
  obtain ⟨t,⟨i,j,l⟩,_⟩ := h.least (d := fun t => t ∉ y) e
  refine ⟨t,i,fun r => ⟨fun a => ⟨h.1 t i _ a,not_not.mp (l _ a)⟩,?_⟩⟩
  rintro ⟨a,b⟩
  rcases h.2.2 _ a _ i with z|z|z
  · exact z
  · exact (j (z ▸ b)).elim
  exact (j (k.1 r b t z)).elim

theorem ordinal_comparable (h : OrdinalSet x) (k : OrdinalSet y) :
    x ∈ y ∨ x = y ∨ y ∈ x := by
  by_cases a : x ⊆ y
  · by_cases b : y ⊆ x
    · exact .inr (.inl (ZFSet.ext fun _ => ⟨fun i => a i,fun i => b i⟩))
    obtain ⟨t,i,q⟩ := ordinal_common k h b
    have w : t = x := ZFSet.ext fun r => (q r).trans (and_iff_right_of_imp (fun u => a u))
    exact .inl (w ▸ i)
  obtain ⟨t,i,q⟩ := ordinal_common h k a
  have b : y ⊆ x := by
    by_contra e
    obtain ⟨u,j,r⟩ := ordinal_common k h e
    have w : t = u := ZFSet.ext fun z => (q z).trans (and_comm.trans (r z).symm)
    exact mem_irrefl t ((q t).mpr ⟨i,w.symm ▸ j⟩)
  have w : t = y := ZFSet.ext fun r => (q r).trans (and_iff_right_of_imp (fun u => b u))
  exact .inr (.inr (w ▸ i))

include B in
theorem bounded_ordinal (m : T ∈ M) (s : x ⊆ T) (h : OrdinalSet x) : x ∈ M := by
  have u : ZFSet.sep OrdinalSet T ∈ M :=
    coded B.space m (two m m) (Test.ordinal B.space input)
  by_contra n
  have e : x = ZFSet.sep OrdinalSet T := by
    refine ZFSet.ext fun y => ⟨fun i => mem_sep.mpr ⟨s i,h.sub i⟩,?_⟩
    intro i
    have ym := B.transitive u i
    rcases ordinal_comparable h (mem_sep.mp i).2 with j|j|j
    · exact (n (B.transitive ym j)).elim
    · exact (n (j.symm ▸ ym)).elim
    exact j
  exact n (e.symm ▸ u)

def SameOrdinals (M N : ZFSet.{u}) := ∀ x, OrdinalSet x → (x ∈ N ↔ x ∈ M)

include B g in
theorem same_ordinals (q : ModelCollection M) : SameOrdinals M (extension P G) := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro o
    refine ⟨?_,fun j => stock_in_extension P g B.axioms.basic j⟩
    intro m
    obtain ⟨T,tm,r⟩ := old_elements_bound B g q m
    exact bounded_ordinal B tm (fun y i =>
      r _ i ((ih y i (o.sub i)).mp (extension_transitive P G m i))) o

def NoNewOrdinalSequences (M N : ZFSet.{u}) :=
  ∀ I ∈ M, Below M I omega → ∀ F ∈ N, ∀ X, IsFunc I X F →
    (∀ i z, pair i z ∈ F → OrdinalSet z) → F ∈ M

include B g in
theorem old_ordinal_sequences (q : ModelCollection M)
    (old : ∀ I ∈ M, Below M I omega → ∀ X ∈ M, ∀ F ∈ extension P G, IsFunc I X F → F ∈ M) :
    NoNewOrdinalSequences M (extension P G) := by
  intro I im i F fm X f o
  have u := ordinary_unions B g (ordinary_unions B g fm)
  obtain ⟨Y,ym,e⟩ := old_elements_bound B g q u
  refine old I im i Y ym F fm ⟨?_,f.2⟩
  intro z h
  obtain ⟨j,jm,k,_,rfl⟩ := mem_prod.mp (f.1 h)
  have t : k ∈ sUnion (sUnion F) := mem_sUnion.mpr ⟨({j,k} : ZFSet.{u}),
    mem_sUnion.mpr ⟨_,h,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩
  exact pair_mem_prod.mpr ⟨jm,e k t ((same_ordinals B g q k (o _ _ h)).mp
    (extension_transitive P G u t))⟩

include B in
theorem m2_ordinals (q : ModelCollection M) (v : Levels M l a b c t) (D : FirstStages M a c t)
    {J : Set D.full.Conditions} (j : Generic D.full J) :
    NoNewOrdinalSequences M (extension D.prep (D.m3.left J)) := by
  have h := first_outcome B v D j
  exact old_ordinal_sequences B h.inputs.1 q h.old

end IU1634.Internal
