import RealSquare1634

/-! Pull back a square test along two different pairs of faces. Even
and odd output bits read disjoint pairs of labels. No Borel code
assumption is made about the four ternary label functions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open EastonBV IU1634.Borel
open IU1633 (Cylinder lit hit FSigma openValue)
variable {B : Type} [CompleteBooleanAlgebra B]

def pairAt (n : ℕ) : Fin 2 → Fin 4 := if n % 2 = 0 then ![0,1] else ![2,3]

def alternate (D : Borel.Decoder B) : MapN B 4 :=
  fun z n => D (z (pairAt n 0)) (z (pairAt n 1)) n

def faceBits (D : MapN B 4) : Prop :=
  ∀ n, ∃ W : Name B, EastonBV.Name.sub W (IU1633.Names.space B (Fin 4)) = ⊤ ∧
    IU1633.Names.NamedFSigma (Fin 4) W ∧
    ∀ z : Reals4 B, IU1633.Names.test W z = D z n

def liftCylinder (j : Fin 2 → Fin 4) (c : Cylinder (Fin 2)) : Cylinder (Fin 4) :=
  c.image fun t => (j t.1,t.2)

theorem lift_hit (j : Fin 2 → Fin 4) (c : Cylinder (Fin 2)) (x : Reals4 B) :
    hit (liftCylinder j c) x = hit c (x ∘ j) := by
  refine le_antisymm (le_iInf fun a => ?_) (le_iInf fun a => ?_)
  · exact iInf_le (fun b : liftCylinder j c => lit (x b.val.1 b.val.2.1) b.val.2.2)
      ⟨(j a.val.1,a.val.2), Finset.mem_image_of_mem (fun t => (j t.1,t.2)) a.property⟩
  obtain ⟨t,ht⟩ := a
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  exact iInf_le (fun b : c => lit (x (j b.val.1) b.val.2.1) b.val.2.2) ⟨u,hu⟩

theorem pull_test (j : Fin 2 → Fin 4) {T : IU1633.Test B (Fin 2)} (h : FSigma T) :
    FSigma (fun x : Reals4 B => T (x ∘ j)) := by
  obtain ⟨w,hw⟩ := h
  let v (m : ℕ) (d : Cylinder (Fin 4)) := ⨆ c : {c // liftCylinder j c = d}, w m c.val
  refine ⟨v,fun x => (hw (x ∘ j)).trans (iSup_congr fun m => congrArg (fun b : B => bᶜ) ?_)⟩
  apply le_antisymm
  · refine iSup_le fun c => le_iSup_of_le (liftCylinder j c) ?_
    rw [lift_hit]
    exact inf_le_inf_right _ (le_iSup (fun e : {e // liftCylinder j e = liftCylinder j c} =>
      w m e.val) ⟨c,rfl⟩)
  refine iSup_le fun d => ?_
  unfold v
  rw [iSup_inf_eq]
  refine iSup_le fun c => le_iSup_of_le c.val ?_
  rw [← lift_hit, c.property]

theorem alternate_bits {D : Borel.Decoder B} (h : namedBits D) : faceBits (alternate D) := by
  intro n
  obtain ⟨W,_,hs,e⟩ := h n
  have h' := pull_test (pairAt n) ((IU1633.Names.fsigma_iff _ W).mpr hs)
  obtain ⟨U,hu,he⟩ := (IU1633.Names.test_iff _).mp (IU1633.fsigma_ext h')
  refine ⟨U,hu,(IU1633.Names.fsigma_iff _ U).mp (he.symm ▸ h'),fun z => ?_⟩
  have hz : z ∘ pairAt n = ![z (pairAt n 0),z (pairAt n 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  change IU1633.Names.test W (z ∘ pairAt n) = _
  rw [hz,e]
  rfl

/-- Pairing is used only to form the inputs of the independent unary
labels. Its two bits of address are outside the argument omitted by
each respective ternary label. -/
def pairReal (x y : RealName B) : RealName B :=
  IU1633.bundle (fun i => if i = 0 then x else y)

theorem pair_congr {x y u v : RealName B} {b : B}
    (hx : b ≤ equal x u) (hy : b ≤ equal y v) :
    b ≤ equal (pairReal x y) (pairReal u v) := by
  refine le_iInf fun k => ?_
  simp only [pairReal, IU1633.bundle]
  split
  · exact hx.trans (iInf_le _ _)
  · exact hy.trans (iInf_le _ _)

def unpack (x y : RealName B) : Reals4 B :=
  ![IU1633.row y 0,IU1633.row x 0,IU1633.row y 1,IU1633.row x 1]

omit [CompleteBooleanAlgebra B] in
theorem unpack_pair (x : Reals4 B) :
    unpack (pairReal (x 1) (x 3)) (pairReal (x 0) (x 2)) = x := by
  funext i
  simp only [unpack,pairReal,IU1633.row_bundle]
  fin_cases i <;> rfl

theorem alternate_universal {D : Borel.Decoder B} (h : strongSquare D) :
    universal4 (alternate D) := by
  constructor
  · intro x y b _ hxy
    exact le_iInf fun n => (h.1 _ _ _ _ b le_top (hxy (pairAt n 0))
      (hxy (pairAt n 1))).trans (iInf_le _ n)
  intro A p ha
  have valid : lawful p (fun x y => A (unpack x y)) := by
    intro x y u v b hb hx hy
    have step {s t : RealName B} (he : b ≤ equal s t) (i : ℕ) :
        b ≤ equal (IU1633.row s i) (IU1633.row t i) :=
      le_iInf fun k => he.trans (iInf_le _ (Nat.pair i k))
    apply ha _ _ b hb
    intro i
    fin_cases i
    · exact step hy 0
    · exact step hx 0
    · exact step hy 1
    · exact step hx 1
  obtain ⟨f,g,hf,hg,hfg⟩ := h.2 _ p valid
  let P (s : RealName B → RealName B) (a b : Fin 3) : MapN B 3 :=
    fun t => s (pairReal (t a) (t b))
  have loc (s : RealName B → RealName B) (hs : unary s) (a b : Fin 3) :
      Local ⊤ (P s a b) :=
    fun x y _ _ he => (pair_congr (he a) (he b)).trans (hs _ _)
  refine ⟨![P f 0 2,P g 0 1,P f 1 2,P g 0 2],?_,fun x => ?_⟩
  · intro i
    fin_cases i
    · exact loc f hf 0 2
    · exact loc g hg 0 1
    · exact loc f hf 1 2
    · exact loc g hg 0 2
  have eq := hfg (pairReal (x 1) (x 3)) (pairReal (x 0) (x 2))
  rw [unpack_pair] at eq
  refine le_iInf fun n => ?_
  unfold alternate pairAt
  split <;> exact eq.trans (iInf_le _ n)

end IU1634.FaceRead
