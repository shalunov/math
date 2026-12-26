import SectionBorel1634

/-! Projecting a named tree and a single evaluation to the ccc factor.
For well-foundedness test the induction principle on all lifted subsets.
No preservation of unrestricted Boolean quantifiers is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order Set IU1631 IU1632 EastonGround
universe u
variable {P Q : Type u} [Preorder P] [Preorder Q]

structure TreeSection (p : P) (c : Code (PosetRO (P × Q))) (d : Code (PosetRO Q)) : Prop where
  left : ∀ i j, Section p (c.left i j) (d.left i j)
  right : ∀ i j, Section p (c.right i j) (d.right i j)
  pos : ∀ i j, Section p (c.pos i j) (d.pos i j)
  neg : ∀ i j, Section p (c.neg i j) (d.neg i j)

theorem section_tree [Nonempty P] [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (c : Code (PosetRO (P × Q))) (base : P) :
    ∃ p ≤ base, ∃ d : Code (PosetRO Q), TreeSection p c d := by
  let m (b : Bool × Bool) :=
    if b.1 then (if b.2 then c.left else c.right) else (if b.2 then c.pos else c.neg)
  obtain ⟨p,hp,g,h⟩ := local_section hP hQ
    (fun z : (Bool × Bool) × ℕ × ℕ => m z.1 z.2.1 z.2.2) base
  let d : Code (PosetRO Q) := {
    left := fun i j => g ((true,true),i,j)
    right := fun i j => g ((true,false),i,j)
    pos := fun i j => g ((false,true),i,j)
    neg := fun i j => g ((false,false),i,j)
  }
  exact ⟨p,hp,d,fun i j => h ((true,true),i,j),fun i j => h ((true,false),i,j),
    fun i j => h ((false,true),i,j),fun i j => h ((false,false),i,j)⟩

namespace TreeSection
variable {p t : P} {q : Q} {c : Code (PosetRO (P × Q))} {d : Code (PosetRO Q)}

theorem of_le (h : TreeSection p c d) (ht : t ≤ p) : TreeSection t c d :=
  ⟨fun i j => (h.left i j).of_le ht,fun i j => (h.right i j).of_le ht,
    fun i j => (h.pos i j).of_le ht,fun i j => (h.neg i j).of_le ht⟩

theorem down_wf (h : TreeSection p c d) (hw : condition (p,q) ≤ c.wf) :
    condition q ≤ d.wf := by
  refine le_iInf fun s => ?_
  have hs := hw.trans (iInf_le _ (rightLift P ∘ s))
  refine Section.down ?_ hs
  exact (Section.meet fun i => (Section.meet fun j =>
    ((h.pos i j).sup (h.neg i j)).imp (Section.lifted p (s j))).imp
      (Section.lifted p (s i))).imp (Section.meet fun i => Section.lifted p (s i))

theorem down_step (h : TreeSection p c d)
    {x y v : RealName (PosetRO (P × Q))} {x' y' v' : RealName (PosetRO Q)}
    (hx : ∀ n, Section p (x n) (x' n)) (hy : ∀ n, Section p (y n) (y' n))
    (hv : ∀ n, Section p (v n) (v' n)) (i : ℕ)
    (he : condition (p,q) ≤ same (v i) (c.step x y v i)) :
    condition q ≤ same (v' i) (d.step x' y' v' i) := by
  refine (Section.equiv (hv i) ?_).down he
  exact ((Section.join fun n => (h.left i n).inf (hx n)).sup
    (Section.join fun n => (h.right i n).inf (hy n))).sup
      (Section.join fun j => ((h.pos i j).inf (hv j)).sup ((h.neg i j).inf (hv j).compl))

end TreeSection

theorem same_trans {B : Type u} [CompleteBooleanAlgebra B] {a b c p : B}
    (h : p ≤ same a b) (h' : p ≤ same b c) : p ≤ same a c := by
  have he := (local_same h).trans (local_same h')
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · exact he.le.trans inf_le_right
  · exact he.ge.trans inf_le_right

/-- Only node values at the disputed pair need to be read. -/
theorem read_one {κ : Cardinal.{u}} {S : Set (Coord κ)} {p : RO κ}
    {d : Code (RO κ)} {x y v : RealName (RO κ)}
    (hc : Kept S d) (hx : ∀ n, IU1637Cohen.Supported S (x n))
    (hy : ∀ n, IU1637Cohen.Supported S (y n))
    (hp : IU1637Cohen.Supported S p) (hw : p ≤ d.wf)
    (he : ∀ i, p ≤ same (v i) (d.step x y v i)) :
    IU1637Cohen.Supported S (p ⊓ v 0) := by
  have hi := hw.trans (iInf_le _ (fun i => known S (v i)))
  have step := step_known hc hx hy hp he
  have hk := (le_inf le_rfl (le_iInf step)).trans (le_himp_iff.mp hi)
  exact read_of_known hp (hk.trans (iInf_le _ 0))

end IU1634.Borel
