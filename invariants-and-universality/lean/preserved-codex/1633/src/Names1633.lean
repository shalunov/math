import API1633

/-! §16.3.3. Comparison with W-names. Each subset of a fixed set is
normalized by its membership values. Real labels form a single function
on the original dependent keys. A test may be any named subset of the
full space of real tuples. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633.Names
open IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B E I : Type u} [CompleteBooleanAlgebra B] {X : I → Type u}

def roster (E : Type u) : PSet.{u} := PSet.mk E Raw.label

def subset (a : E → B) : Name B :=
  .sup E (fun x => check (Raw.label x)) a

def bits (A : Name B) (x : E) : B := mem (check (Raw.label x)) A

theorem bits_subset (a : E → B) (x : E) : bits (subset a) x = a x :=
  ground_indicator_read Raw.label Raw.label_inj a x

theorem subset_typed (a : E → B) : sub (subset a) (check (roster E)) = ⊤ := by
  refine top_unique (le_iInf fun i => le_himp_iff.mpr ?_)
  exact le_top.trans (entry_mem (check (roster E)) i)

theorem normalize {p : B} {A : Name B} (h : p ≤ sub A (check (roster E))) :
    p ≤ beq A (subset (bits (E := E) A)) :=
  normalize_check_subset _ h

/-- ℕ with the fixed coding of checked keys used in §16.3.1. -/
abbrev NatKey := ULift.{u} ℕ

def real (x : RealName B) : Name B := subset (fun n : NatKey.{u} => x n.down)
def stream (R : Name B) : RealName B := fun n => bits R (ULift.up.{u} n)

theorem normalize_real {p : B} {R : Name B}
    (h : p ≤ sub R (check (roster NatKey))) : p ≤ beq R (real (stream R)) :=
  normalize h

private theorem sub_real {p : B} {x y : RealName B} :
    p ≤ sub (real x) (real y) ↔ ∀ n, p ⊓ x n ≤ y n := by
  change (p ≤ ⨅ n : NatKey.{u}, x n.down ⇨
    bits (subset (fun m : NatKey.{u} => y m.down)) n) ↔ _
  simp only [bits_subset, le_iInf_iff, le_himp_iff]
  exact ⟨fun h n => h ⟨n⟩, fun h n => h n.down⟩

theorem real_eq {p : B} {x y : RealName B} :
    p ≤ beq (real x) (real y) ↔ Agree p x y := by
  rw [beq_iff, le_inf_iff, sub_real, sub_real]
  exact ⟨fun h n => le_antisymm (le_inf inf_le_left (h.1 n)) (le_inf inf_le_left (h.2 n)),
    fun h => ⟨fun n => (h n).le.trans inf_le_right, fun n => (h n).ge.trans inf_le_right⟩⟩

def tuple (x : I → RealName B) : Name B := graph (fun i => real (x i))

theorem tuple_eq {p : B} {x y : I → RealName B} :
    p ≤ beq (tuple x) (tuple y) ↔ ∀ i, Agree p (x i) (y i) := by
  simp only [tuple, graph_eq, le_iInf_iff, real_eq]

def space (B I : Type u) [CompleteBooleanAlgebra B] : Name B :=
  .sup (I → RealName B) tuple (fun _ => ⊤)

def test (D : Name B) : Test B I := fun x => mem (tuple x) D
def testName (T : Test B I) : Name B := .sup (I → RealName B) tuple T

theorem testName_typed (T : Test B I) : sub (testName T) (space B I) = ⊤ := by
  refine top_unique (le_iInf fun i => le_himp_iff.mpr ?_)
  exact le_top.trans (entry_mem (space B I) i)

theorem normalize_test {p : B} {D : Name B} (h : p ≤ sub D (space B I)) :
    p ≤ beq D (testName (test (I := I) D)) := by
  have hn := normalize_subset h
  simp only [space, idx, weight, item, top_inf_eq, indicator] at hn
  exact hn

private theorem mem_cut (D : Name B) {p : B} {x y : Name B} (h : p ≤ beq x y) :
    p ⊓ mem x D = p ⊓ mem y D :=
  le_antisymm (le_inf inf_le_left ((inf_le_inf_right _ h).trans (mem_congr_item _ _ _)))
    (le_inf inf_le_left ((inf_le_inf_right _ (h.trans_eq (beq_symm _ _))).trans
      (mem_congr_item _ _ _)))

theorem test_ext (D : Name B) : Extensional (test (I := I) D) :=
  fun _ _ _ h => mem_cut D (tuple_eq.mpr h)

/-- Exactly the extensional operations arise from a single named set.
The index type contains all Boolean streams, including new reals. -/
theorem test_iff (T : Test B I) :
    Extensional T ↔ ∃ D : Name B, sub D (space B I) = ⊤ ∧ test D = T := by
  constructor
  · intro h
    refine ⟨testName T, testName_typed T, funext fun x => ?_⟩
    change (⨆ y : I → RealName B, T y ⊓ beq (tuple x) (tuple y)) = T x
    apply le_antisymm
    · refine iSup_le fun y => ?_
      rw [inf_comm]
      exact (h _ x y (tuple_eq.mp le_rfl)).ge.trans inf_le_right
    · exact le_iSup_of_le x (by rw [beq_refl, inf_top_eq])
  · rintro ⟨D,_,rfl⟩
    exact test_ext D

def typedLabels (X : I → Type u) (L : Name B) : B :=
  Raw.reads (Sigma X) L ⊓ ⨅ k : Sigma X, sub (Raw.read L k) (check (roster NatKey))

def evaluate (π : ∀ i, E → X i) (D L : Name B) (x : E) : B :=
  mem (graph (fun i => Raw.read L (⟨i,π i x⟩ : Sigma X))) D

/-- One named family of independent labellings, chosen before the
universal quantifier over sites and using exactly the original π. -/
def NamedUniversal (π : ∀ i, E → X i) (D : Name B) : Prop :=
  ∀ (p : B) (A : Name B), p ≤ sub A (check (roster E)) →
    ∃ L : Name B, p ≤ typedLabels X L ∧ ∀ x, p ⊓ bits A x = p ⊓ evaluate π D L x

theorem universal_iff (π : ∀ i, E → X i) (D : Name B) :
    Universal π (test D) ↔ NamedUniversal π D := by
  constructor
  · intro hu p A _
    obtain ⟨f,hf⟩ := hu (bits A)
    let F := fun k : Sigma X => real (f k.1 k.2)
    refine ⟨graph F, le_inf (le_top.trans (Raw.family_graph F).1.ge) (le_iInf ?_), ?_⟩
    · intro k
      have he := (graph_read F k).ge
      rw [beq_iff] at he
      have hs : p ≤ sub (Raw.read (graph F) k) (F k) :=
        le_top.trans (he.trans inf_le_left)
      have ht : p ≤ sub (F k) (check (roster NatKey)) :=
        le_top.trans (subset_typed _).ge
      exact le_iInf fun i => le_himp_iff.mpr
        ((le_inf inf_le_left (sub_apply hs i)).trans (mem_congr_set ht))
    · intro x
      rw [hf x]
      apply mem_cut D
      rw [tuple, graph_eq]
      exact le_iInf fun i => le_top.trans
        ((graph_read F ⟨i,π i x⟩).ge.trans_eq (beq_symm _ _))
  · intro hu a
    obtain ⟨L,ht,hL⟩ := hu ⊤ (subset a) (subset_typed a).ge
    refine ⟨fun i z => stream (Raw.read L (⟨i,z⟩ : Sigma X)), fun x => ?_⟩
    have hx := hL x
    rw [top_inf_eq, top_inf_eq, bits_subset] at hx
    refine hx.trans ?_
    have he : ⊤ ≤ beq (graph (fun i => Raw.read L (⟨i,π i x⟩ : Sigma X)))
        (tuple (fun i => stream (Raw.read L (⟨i,π i x⟩ : Sigma X)))) := by
      rw [tuple, graph_eq]
      exact le_iInf fun i => normalize_real
        ((ht.trans inf_le_right).trans (iInf_le _ (⟨i,π i x⟩ : Sigma X)))
    simpa only [top_inf_eq, test, evaluate] using mem_cut D he

/-- Mix the bit values along a partition. -/
def paste {J : Type u} (r : J → RealName B) (a : Index B J) : RealName B :=
  fun n => ⨆ i, a.piece i ⊓ r i n

theorem paste_at {J : Type u} (r : J → RealName B) (a : Index B J)
    (i : J) {p : B} (hp : p ≤ a.piece i) :
    Agree p (paste r a) (r i) := by
  intro n
  unfold paste
  apply le_antisymm
  · rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    rcases eq_or_ne i j with rfl | ne
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · exact ((inf_le_inf hp inf_le_left).trans (a.apart ne).le_bot).trans bot_le
  · exact le_inf inf_le_left (le_iSup_of_le i (inf_le_inf hp le_rfl))

def witness (π : ∀ i, E → X i) (D A L : Name B) : B :=
  typedLabels X L ⊓ ⨅ x, ((bits A x ⇨ evaluate π D L x) ⊓ (evaluate π D L x ⇨ bits A x))

/-- The Boolean quantifiers over targets and independent labellings run
over all W-names. One witness must work at all sites simultaneously. -/
def universalTruth (π : ∀ i, E → X i) (D : Name B) : B :=
  ⨅ A : Name B, sub A (check (roster E)) ⇨ ⨆ L : Name B, witness π D A L

theorem truth_iff (π : ∀ i, E → X i) (D : Name B) :
    Universal π (test D) ↔ universalTruth π D = ⊤ := by
  constructor
  · intro hu
    refine top_unique (le_iInf fun A => le_himp_iff.mpr ?_)
    rw [top_inf_eq]
    obtain ⟨L,ht,he⟩ := (universal_iff π D).mp hu _ A le_rfl
    refine le_iSup_of_le L (le_inf ht (le_iInf fun x => ?_))
    exact le_inf (le_himp_iff.mpr ((he x).le.trans inf_le_right))
      (le_himp_iff.mpr ((he x).ge.trans inf_le_right))
  · intro hu a
    have : Nonempty (Name B) := ⟨empty⟩
    have hg := le_himp_iff.mp (hu.ge.trans (iInf_le _ (subset a)))
    rw [subset_typed, top_inf_eq] at hg
    obtain ⟨J,P,L,hL⟩ := Raw.choosePieces (witness π D (subset a)) hg
    simp only [top_inf_eq] at hL
    let r (i : I) (z : X i) (j : J) := stream (Raw.read (L j) (⟨i,z⟩ : Sigma X))
    let f (i : I) (z : X i) := paste (r i z) P
    refine ⟨f, fun x => ?_⟩
    have hlocal (j : J) : P.piece j ⊓ a x =
        P.piece j ⊓ test D (fun i => f i (π i x)) := by
      have he := ((hL j).trans inf_le_right).trans (iInf_le _ x)
      rw [bits_subset] at he
      have hc : P.piece j ⊓ a x = P.piece j ⊓ evaluate π D (L j) x :=
        le_antisymm (le_inf inf_le_left (le_himp_iff.mp (he.trans inf_le_left)))
          (le_inf inf_le_left (le_himp_iff.mp (he.trans inf_le_right)))
      refine hc.trans (mem_cut D ?_)
      rw [tuple, graph_eq]
      refine le_iInf fun i => ?_
      have ht : P.piece j ≤ typedLabels X (L j) := (hL j).trans inf_le_left
      have hx := normalize_real ((ht.trans inf_le_right).trans
        (iInf_le _ (⟨i,π i x⟩ : Sigma X)))
      have hy := real_eq.mpr (paste_at (r i (π i x)) P j le_rfl)
      exact (le_inf hx (hy.trans_eq (beq_symm _ _))).trans (beq_trans _ _ _)
    have h := iSup_congr hlocal
    rwa [← iSup_inf_eq, ← iSup_inf_eq, P.total, top_inf_eq, top_inf_eq] at h

/-- All the countably many open complements are coded by one name for
a subset of the ground set of pairs of indices and finite cylinders. -/
def NamedFSigma (I : Type u) (D : Name B) : Prop :=
  ∃ W : Name B, sub W (check (roster (ℕ × Cylinder I))) = ⊤ ∧
    ∀ x : I → RealName B, mem (tuple x) D =
      ⨆ m : ℕ, (openValue (fun c => bits W (m,c)) x)ᶜ

theorem fsigma_iff (I : Type u) (D : Name B) :
    FSigma (test (I := I) D) ↔ NamedFSigma I D := by
  constructor
  · rintro ⟨w,hw⟩
    let a := fun q : ℕ × Cylinder I => w q.1 q.2
    refine ⟨subset a, subset_typed a, fun x => ?_⟩
    simp only [bits_subset, a]
    exact hw x
  · rintro ⟨W,_,hw⟩
    exact ⟨fun m c => bits W (m,c), hw⟩

theorem extension_iff {κ : Cardinal.{u}} (π : ∀ i, E → X i)
    (C : ∀ B : Type u, [CompleteBooleanAlgebra B] → Test B I → Prop) :
    Extension π κ C ↔
      ∃ (B : Type u) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B),
        CCC B ∧ DensityLE B κ ∧ Continuum B κ ∧
        ∃ D : Name B, sub D (space B I) = ⊤ ∧ C B (test D) ∧ universalTruth π D = ⊤ := by
  constructor
  · rintro ⟨B,inst,nt,hc,hd,hcκ,T,he,ht,hu⟩
    obtain ⟨D,hD,rfl⟩ := (test_iff T).mp he
    exact ⟨B,inst,nt,hc,hd,hcκ,D,hD,ht,(truth_iff π D).mp hu⟩
  · rintro ⟨B,inst,nt,hc,hd,hcκ,D,_,ht,hu⟩
    exact ⟨B,inst,nt,hc,hd,hcκ,test D,test_ext D,ht,(truth_iff π D).mpr hu⟩

end IU1633.Names
end

#print axioms IU1633.Names.normalize
#print axioms IU1633.Names.normalize_real
#print axioms IU1633.Names.normalize_test
#print axioms IU1633.Names.test_iff
#print axioms IU1633.Names.universal_iff
#print axioms IU1633.Names.truth_iff
#print axioms IU1633.Names.fsigma_iff
#print axioms IU1633.Names.extension_iff
