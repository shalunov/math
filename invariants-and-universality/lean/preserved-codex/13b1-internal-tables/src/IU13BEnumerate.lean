import IU13BAntichain

/-! Numbering a nonempty antichain by its stems inside M. Unused
indices are sent to a fixed member, yielding an actual total graph. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E

def index (i b : Tm) := exm fun w => exm fun h => equal b (op w (op i h))
def enumerate : Formula :=
  (fun (n y d z : Tm) => Eb n fun i => Eb y fun b =>
    both (equal z (op i b)) (either (index i b)
      (both (equal b d) (Ab y fun t => negation (index i t)))))
    (bound 0) (bound 1) (bound 2) (bound 3) 4

theorem enumerate_ok : enumerate.Scoped 4 := by decide
end Form

def Index (M i b : Z) := ∃ w ∈ M, ∃ h ∈ M, b = pair w (pair i h)

theorem index_iff (P : InternalForcing M) {b : Second} (m : sndCode b ∈ M) (i : Z) :
    Index M i (sndCode b) ↔ idOf b.s = i := by
  constructor
  · rintro ⟨w,_,h,_,e⟩
    exact (pair_inj.mp (pair_inj.mp e).2).1
  · rintro rfl
    obtain ⟨l,r⟩ := parts P m
    exact ⟨_,l,_,(parts P r).2,rfl⟩

theorem enumerate_anti (P : InternalForcing M) (B : ModelsGround M)
    (U : SequenceFragment M) (sep : Separates M)
    {W Y : Z} {F : C → C} (hy : Y ∈ M) (a : Anti W F Y) {d : Z} (hd : d ∈ Y) :
    Enumerated M Y := by
  classical
  have cv : Params M [d,Y,omegaSet] :=
    cons (cons (cons (by simp [Params]) U.omega_mem) hy) (P.down hy hd)
  have box := (B.checkFragment P).prod U.omega_mem hy
  have cut' : DecisionFormula.Separate M (prod omegaSet Y) (fun z =>
      ∃ i ∈ omegaSet, ∃ b ∈ Y, z = pair i b ∧
        (Index M i b ∨ b = d ∧ ∀ t ∈ Y, ¬ Index M i t)) :=
    cut P B sep _ cv _ Form.enumerate_ok box
  obtain ⟨T,ht,v⟩ := cut'
  have unique {i b c} (l : b ∈ Y) (r : c ∈ Y) (h : Index M i b) (k : Index M i c) :
      b = c := by
    obtain ⟨p,rfl⟩ := mem_range.mp (a.1 l)
    obtain ⟨q,rfl⟩ := mem_range.mp (a.1 r)
    exact congrArg sndCode (a.same l r (((index_iff P (P.down hy l) i).mp h).trans
      ((index_iff P (P.down hy r) i).mp k).symm))
  let f (n : ℕ) := if h : ∃ b ∈ Y, Index M (digit n) b then h.choose else d
  have spec (n : ℕ) (b : Z) :
      b = f n ↔ b ∈ Y ∧ (Index M (digit n) b ∨ b = d ∧ ∀ t ∈ Y, ¬ Index M (digit n) t) := by
    unfold f
    split
    next h =>
      constructor
      · rintro rfl
        exact ⟨h.choose_spec.1,Or.inl h.choose_spec.2⟩
      · rintro ⟨m,k|⟨_,g⟩⟩
        · exact unique m h.choose_spec.1 k h.choose_spec.2
        · exact (g _ h.choose_spec.1 h.choose_spec.2).elim
    next h =>
      exact ⟨fun e => ⟨e.symm ▸ hd,.inr ⟨e,fun _ k g => h ⟨_,k,g⟩⟩⟩,
        fun ⟨m,k⟩ => k.elim (fun l => (h ⟨_,m,l⟩).elim) And.left⟩
  have inside (n : ℕ) := ((spec n _).mp rfl).1
  refine ⟨f,?_,?_⟩
  · have eq : seqCode f = T := by
      apply ZFSet.ext
      intro z
      constructor
      · intro m
        obtain ⟨n,rfl⟩ := mem_range.mp m
        have b := pair_mem_prod.mpr ⟨mem_omegaSet n,inside n⟩
        exact (v _ (P.down box b)).mpr ⟨b,_,mem_omegaSet n,_,inside n,rfl,((spec n _).mp rfl).2⟩
      · intro m
        obtain ⟨i,hi,b,hb,rfl,k⟩ := ((v _ (P.down ht m)).mp m).2
        obtain ⟨n,rfl⟩ := mem_range.mp hi
        exact (seqCode_iff f n b).mpr ((spec n b).mpr ⟨hb,k⟩)
    rwa [eq]
  · apply ZFSet.ext
    intro z
    constructor
    · intro m
      obtain ⟨n,rfl⟩ := mem_range.mp m
      exact inside n
    · intro m
      obtain ⟨b,rfl⟩ := mem_range.mp (a.1 m)
      exact mem_range.mpr ⟨number b.val.s,((spec _ _).mpr
        ⟨m,Or.inl ((index_iff P (P.down hy m) _).mpr rfl)⟩).symm⟩

end IU13B.Factor
