import IU4101MovedCoordinate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101PhysicalEdgeRows IU4101OrdinalAlphabet IU4101MovedCoordinate
open IU4101SingleMatching IU4101SingleTreeDock IU4101SignedBasis IU4101FiniteBasis IU4102.Native Classical
noncomputable section
namespace IU4101MatchingCertificate
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 50000000
set_option maxRecDepth 14000

def Pinned (P : RawPlan M) (w : N M) (i k l : M.obj) :=
  M.mem i P.a ∧ ∃ a b : N M, a.v = k ∧ b.v = l ∧
    Meets w (cp (rankIndex P i) a) (cp (rankIndex P i) b)

theorem Pinned.moved {P : RawPlan M} {w : N M} {i k l V : M.obj}
    (pin : Pinned P w i k l) (com : Completes P.a P.I V w) :
    IU4102.rel V i k l := by
  obtain ⟨ia,a,b,ka,lb,mt⟩ := pin
  have rd : IU4102.val P.I i (rankIndex P i).v := by
    obtain ⟨n,nv⟩ := IU4103.total P.index ia
    let j : N M := ⟨n,(IU4103.typed P.index nv).2⟩
    exact (rank_index_read (P:=P) (r:=j) nv).symm ▸ nv
  simpa only [hi_cp,ka,lb] using
    com _ _ mt i ia (by simpa only [lo_cp] using rd)

inductive CoordinateProof (P : RawPlan M) (L W x : M.obj) (w : N M) :
    M.obj → M.obj → M.obj → M.obj → Bool → Prop
  | bottom {i k l n m b} : IU4102.void i → Pinned P w i k l →
      (RawTest x i k n m ↔ b = true) → CoordinateProof P L W x w i l n m b
  | edge {i j k l n m v b} : IU4102.succ j i → Pinned P w i k l → Pinned P w j n m →
      (RawTest x i k n v ↔ b = true) → CoordinateProof P L W x w i l m v b
  | path {i k l n m r p c d t b} : IU4102.lim i → M.mem n M.omega → Pinned P w i k l →
      IU4102.rel x i k p → PhysicalLocation M.omega L W i p n r c →
      Pinned P w r c d → IU4102.rel W r t d → (IU4102.val t n m ↔ b = true) →
      CoordinateProof P L W x w i l n m b

theorem CoordinateProof.sound {P : RawPlan M} {L W x V y : M.obj} {w : N M}
    (trees : AddressTrees M.omega P.a L W) (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X)
    (com : Completes P.a P.I V w) (move : MovedDiagram M.omega P.a L W V x y)
    {i k n m : M.obj} {b : Bool} (proof : CoordinateProof P L W x w i k n m b) :
    RawTest y i k n m ↔ b = true := by
  cases proof with
  | bottom h t e => exact (bottom_test_iff per hx hy move (t.moved com) h).trans e
  | edge h t u e => exact (successor_test_iff per hx hy move (t.moved com) h (u.moved com)).trans e
  | path li nw t p here u wo e =>
    exact (limit_test_iff trees per hx hy move (t.moved com) li nw p here (u.moved com) wo).trans e

def TestProof (P : RawPlan M) (L W x : M.obj) (w j : N M) (b : Bool) :=
  (b = true ∧ ¬ ∃ i k n m, readCoord P j.v i k n m) ∨
  ∃ i k n m, readCoord P j.v i k n m ∧ CoordinateProof P L W x w i k n m b

theorem test_proof_sound {P : RawPlan M} {L W x V y : M.obj} {w j : N M}
    (trees : AddressTrees M.omega P.a L W) (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (com : Completes P.a P.I V w)
    (move : MovedDiagram M.omega P.a L W V x y) {b : Bool}
    (proof : TestProof P L W x w j b) :
    IU4102.row P.O j.v y ↔ b = true := by
  rcases proof with ⟨e,blank⟩|⟨i,k,n,m,c,p⟩
  · rw [oldRow_blank P j blank,iff_true_intro hy,iff_true_intro e]
  · exact (oldRow_test P c y).trans ((and_iff_right hy).trans (p.sound trees per hx hy com move))

def SignedProof (P : RawPlan M) (L W x : M.obj) (w c : N M) :=
  ∀ j : N M, j < lo c → look c j ≠ 0 →
    let key := pred (look c j)
    TestProof P L W x w (lo key) (if hi key = 0 then true else false)

theorem signed_proof_sound {P : RawPlan M} {L W x V y C R : M.obj} {w c : N M}
    (trees : AddressTrees M.omega P.a L W) (per : TreeAction M.omega P.a L W V)
    (basis : Refined P C R) (hx : M.mem x P.X) (hy : M.mem y P.X)
    (com : Completes P.a P.I V w) (move : MovedDiagram M.omega P.a L W V x y)
    (proof : SignedProof P L W x w c) :
    IU4102.row R c.v y := by
  apply (basis.rows c y).mpr
  refine ⟨hy,fun j hj nz => (basis.signed_rows _ _).mpr ⟨hy,?_⟩⟩
  have e := test_proof_sound trees per hx hy com move (proof j hj nz)
  unfold signed
  split
  · rename_i h
    exact e.mpr (by rw [ite_eq_left h])
  · rename_i h
    intro q
    have bad := e.mp q
    rw [ite_eq_right h] at bad
    exact Bool.noConfusion bad

/-- One internally finite, literal raw data certificate forces the
entire signed row in every physical completion. All dependencies
are explicit matches of actual slots and concrete original data. -/
theorem signed_proof_is_core_certificate
    {P : RawPlan M} {L W x C R Tests Banks : M.obj} {w c j : N M}
    (trees : AddressTrees M.omega P.a L W) (basis : Refined P C R)
    (bank : ∀ V, M.mem V Banks → TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hc : pairVal Tests j c)
    (proof : SignedProof P L W x w c) :
    Certifies P.a L W P.I P.X R Tests Banks x j w :=
  ⟨c,hc,fun V hv cv _y hy mv => signed_proof_sound trees (bank V hv) basis hx hy cv mv proof⟩

end IU4101MatchingCertificate
