import SliceLaw
namespace IU872.ZF.To823
open IU823FO Ops.Model
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
variable {o : X}
local notation "ℕₘ" => N (face z)
local notation "ℬ" => BN z.ops
local notation "ℛ" => z.model.BR o
local notation "H" => z.model

def bn (i : ℕₘ) : ℬ := ⟨i.v,i.ok⟩
def num (i : ℬ) : ℕₘ := ⟨i.val,i.property⟩
theorem bn_inj {i j : ℕₘ} (e : bn z i = bn z j) : i = j :=
  N.ext (congrArg Subtype.val e)
theorem bn_plus (i j : ℕₘ) : bn z (plus i j) = z.model.stakeAdd (bn z i) (bn z j) :=
  Subtype.ext (z.model.st_val (bn z i) (bn z j) (plus_trace z i j))
theorem bn_s (i : ℕₘ) : bn z (S i) = z.model.bs (bn z i) := rfl
theorem bn_z : bn z 0 = z.model.bz := rfl

def runs (r : ℛ) (i : ℕₘ) : ℕₘ := num z (r (bn z i))

theorem runs_graph (r : ℛ) : Graph (runs z r) r.g := by
  intro t
  constructor
  · intro e
    obtain ⟨i,v,hi,hv,rfl⟩ := r.rt.1.1 _ e
    let j : ℕₘ := ⟨i,hi⟩
    exact ⟨j,congrArg (z.ops.op i) (z.model.app_unique r.rt.1
      (show z.ops.App r.g i v from e) (r.app (bn z j)))⟩
  · rintro ⟨i,rfl⟩
    exact r.app (bn z i)

theorem runs_eq (r : ℛ) : val (face z) r.g = runs z r := (runs_graph z r).fun_eq

theorem br_trace (f g : ℛ) (a : ℕₘ) (b : ℕₘ) (step : ℕₘ → ℕₘ → ℕₘ)
    (base : f (bn z a) = bn z b)
    (next : ∀ i j, g (z.model.bp (bn z a) (z.model.bp (bn z i) (bn z j))) = bn z (step i j))
    (n : ℕₘ) :
    f.prim g (z.model.bp (bn z a) (bn z n)) = bn z (iter b step n) := by
  let r := (f.prim g).comp ((z.model.brK o (bn z a)).pair (BR.I H o))
  have spec (i : ℕₘ) :
      bn z (val (face z) r.g i) = f.prim g (z.model.bp (bn z a) (bn z i)) := by
    rw [runs_eq z r]
    change r (bn z i) = _
    simp only [r,BR.comp_app,BR.pair_app,Ops.Model.brK_app,BR.ii]
  have t : Trace b step n r.g := by
    constructor
    · apply bn_inj z
      rw [spec,bn_z,BR.prim_z,base]
    · intro i _
      apply bn_inj z
      rw [spec,bn_s,BR.prim_s,← spec,next]
  rw [t.unique,spec]

def triangular (z : ZFAD E) (o : X) : z.model.BR o :=
  let h := z.model
  let l := BR.L h o
  let r := BR.R h o
  let g := (h.brPlus o).comp ((r.comp r).pair ((BR.S h o).comp (l.comp r)))
  ((BR.Z h o).prim g).comp ((BR.Z h o).pair (BR.I h o))

theorem tri_br (i : ℕₘ) : triangular z o (bn z i) = bn z (tri i) := by
  simp only [triangular,BR.comp_app,BR.pair_app,BR.ii,BR.z]
  unfold tri
  apply br_trace (a:=0)
  · exact BR.z _
  · intro i j
    simp only [BR.comp_app,BR.pair_app,BR.r,BR.l,BR.s,br_plus,bn_plus,bn_s]

def cantor (z : ZFAD E) (o : X) : z.model.BR o :=
  let h := z.model
  (h.brPlus o).comp (((triangular z o).comp (h.brPlus o)).pair (BR.R h o))

theorem cp_br (i j : ℕₘ) :
    cantor z o (z.model.bp (bn z i) (bn z j)) = bn z (cp i j) := by
  simp only [cantor,BR.comp_app,BR.pair_app,BR.r,br_plus,← bn_plus,tri_br,cp]

end
end IU872.ZF.To823
