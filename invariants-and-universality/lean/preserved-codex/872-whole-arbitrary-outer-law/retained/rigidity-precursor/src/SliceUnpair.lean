import SlicePrograms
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

theorem cantor_total {M : Model.{u}} (i : N M) : ∃ a b, i = cp (M:=M) a b := by
  apply D.ind (r:=fun i => ∃ a b, i = cp (M:=M) a b) _ _ _ i
  · fd
  · refine ⟨0,0,?_⟩
    simp only [cp,p0,tri]
    exact (IU823FO.iter_zero (0 : N M) (s:=fun i j => plus j (S i)) stT).symm
  · rintro j ⟨a,b,rfl⟩
    rcases casesN a with rfl|⟨c,rfl⟩
    · refine ⟨S b,0,?_⟩
      rw [cp,cp,p0,p0,ts,comm 0,p0,ps]
    · refine ⟨c,S b,?_⟩
      rw [cp,cp,sp,ps,ps]

def comparePair (z : ZFAD E) (o : X) : z.model.BR o :=
  let h := z.model
  let test := h.brEqual ((cantor z o).comp (BR.R h o)) (BR.L h o)
  test.test (BR.S h o) (BR.Z h o)

theorem compare_pair (i j : ℬ) :
    comparePair z o (z.model.bp i j) = z.model.bz ↔ cantor z o j = i := by
  unfold comparePair
  rw [z.model.br_test_iff]
  simp only [BR.s,BR.z,z.model.bs_ne,and_false,false_or,and_true]
  rw [z.model.br_equal,BR.comp_app,BR.r,BR.l]

theorem square_read (o : X) :
    ∃ r : z.model.BR o, ∀ i j : ℕₘ,
      r (bn z (cp i j)) = z.model.bp (bn z i) (bn z j) := by
  have found (a : ℬ) : ∃ n, comparePair z o (z.model.bp a n) = z.model.bz := by
    obtain ⟨i,j,e⟩ := cantor_total (num z a)
    exact ⟨_,(compare_pair z _ _).mpr ((cp_br z i j).trans (congrArg (bn z) e.symm))⟩
  obtain ⟨r,_,ok⟩ := z.model.seek_total (comparePair z o) found
  refine ⟨r,?_⟩
  intro i j
  have e := (compare_pair z _ _).mp (ok (bn z (cp i j)))
  obtain ⟨u,v,w⟩ := z.model.bsplit (r (bn z (cp i j)))
  rw [w] at e ⊢
  have t : cp (num z u) (num z v) = cp i j :=
    bn_inj z ((cp_br z (o:=o) _ _).symm.trans e)
  obtain ⟨a,b⟩ := cp_inj t
  rw [← a,← b]
  rfl

def square (z : ZFAD E) (o : X) := (square_read z o).choose

theorem square_br (i : ℕₘ) :
    square z o (bn z i) = z.model.bp (bn z (lo i)) (bn z (hi i)) := by
  obtain ⟨a,b,rfl⟩ := cantor_total i
  rw [lo_cp,hi_cp]
  exact (square_read z o).choose_spec a b

end
end IU872.ZF.To823
