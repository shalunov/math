import IU13BOBitmap

/-! The iterated finite powers of omega have actual enumerations in M. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
namespace Syntax
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def bitmaps : Formula :=
  (fun (N X U A H p : Tm) => Eb N fun i => Eb U fun z => exm fun b =>
    both (equal p (op i z)) (both (member (op i b) A)
      (Ab X fun y => equiv (member y z) (Eb b fun j => member (op j y) H))))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) 6

theorem bitmaps_ok : bitmaps.Scoped 6 := by decide
end Syntax

theorem bitmap_mem (sep : Separates g.M) (rep : Replaces g.M)
    {f : ℕ → Z} (mf : seqCode f ∈ g.M) : seqCode (bitmap f) ∈ g.M := by
  have b := g.B.checkFragment g.P
  have n := g.U.omega_mem
  have mx := range_mem g.P b g.U mf
  have u := pool_mem (finite_powers g.P g.B g.U (finite_clause (P := g.P) g.B sep)) mx
  have ma := masks_mem g sep rep
  have cv : Params g.M [seqCode f,seqCode (tape ∘ sample),pool (range f),range f,omegaSet] :=
    cons (cons (cons (cons (cons (by simp [Params]) n) mx) u) ma) mf
  have box := b.prod n u
  have q : DecisionFormula.Separate g.M (prod omegaSet (pool (range f)))
      (fun p => ∃ i ∈ omegaSet, ∃ z ∈ pool (range f), ∃ m ∈ g.M,
        p = pair i z ∧ pair i m ∈ seqCode (tape ∘ sample) ∧
          ∀ y ∈ range f, y ∈ z ↔ ∃ j ∈ m, pair j y ∈ seqCode f) :=
    cut g.P g.B sep _ cv _ Syntax.bitmaps_ok box
  obtain ⟨D,md,r⟩ := q
  suffices seqCode (bitmap f) = D by rwa [this]
  apply ZFSet.ext
  intro p
  constructor
  · intro l
    obtain ⟨i,rfl⟩ := mem_range.mp l
    have h := pair_mem_prod.mpr ⟨mem_omegaSet i,bitmap_small f i⟩
    exact (r _ (g.P.down box h)).mpr ⟨h,_,mem_omegaSet i,_,bitmap_small f i,_,
      finite_sample g i,rfl,(seqCode_iff _ _ _).mpr rfl,fun y _ => bitmap_iff f i y⟩
  · intro l
    obtain ⟨i,hi,z,hz,m,_,rfl,y,a⟩ := ((r _ (g.P.down md l)).mp l).2
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    obtain rfl := (seqCode_iff _ _ _).mp y
    refine (seqCode_iff _ _ _).mpr (ZFSet.ext fun t => ?_)
    constructor
    · intro h
      exact (bitmap_iff _ _ _).mpr ((a t ((pool_iff.mp hz).1 h)).mp h)
    · intro h
      exact (a t ((pool_iff.mp (bitmap_small f i)).1 h)).mpr ((bitmap_iff _ _ _).mp h)

theorem pool_numbered (sep : Separates g.M) (rep : Replaces g.M)
    {X : Z} (h : Enumerated g.M X) : Enumerated g.M (pool X) := by
  obtain ⟨f,m,rfl⟩ := h
  refine ⟨_,bitmap_mem sep rep m,ZFSet.ext fun z => ?_⟩
  rw [mem_range]
  exact ⟨fun ⟨i,e⟩ => e ▸ bitmap_small f i,bitmap_exhaust f⟩

def layer : ℕ → Z
  | 0 => omegaSet
  | n+1 => pool (layer n)

theorem layer_numbered (g : Ground) (sep : Separates g.M) (rep : Replaces g.M) (n : ℕ) :
    Enumerated g.M (layer n) := by
  induction n with
  | zero => exact ⟨digit,machine_mem g sep rep Primrec.id,rfl⟩
  | succ n h => exact pool_numbered sep rep h

end IU13B.Outer
