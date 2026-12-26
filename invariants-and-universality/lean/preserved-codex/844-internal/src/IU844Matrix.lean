import IU844Root
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


theorem alternative (n l : Num A) (tb : Two b) (sch : WordSchedule A μ)
    (fy : FuncSpace l.val b Y) (sub : ∀ a, a ∈ᵐ R → Sub a Y) :
    MatrixOffer A.w b n.val Y R ∨ MatrixPrice A.w b μ (n+1+1+1+1+1+1).val l.val Y R := by
  by_cases o : MatrixOffer A.w b n.val Y R
  · exact .inl o
  right
  obtain ⟨P,hP⟩ := A.zf.power Y
  have sy := Size.words l tb fy
  obtain ⟨r,sr⟩ := (sy.power hP).subset (Y := R) (fun a ar => (hP a).2 (sub a ar))
  obtain ⟨K,kp,p,mp,hit⟩ := empirical (n := n) sr (sy.nonempty.mp (pow2_pos l)) tb o
  refine build_price (n := n) (d := n+1+1+1+1+1+1) (l := l) sch tb fy ?_ kp mp hit
  rw [pow2_next,factor_pow]

/-- One schedule and one positive dyadic lower bound work simultaneously
at all depths for all finite row families in the model. -/
theorem finite_matrix : FiniteMatrixLemma.{u} := by
  intro M inst zf w hw b tb n nw
  obtain ⟨z,o,ez,so,sb⟩ := tb
  let A : Arithmetic M := ⟨w,z,o,zf,hw,ez,so⟩
  let i : Num A := ⟨n,nw⟩
  obtain ⟨μ,sch⟩ := schedule A
  refine ⟨μ,_,_,_,sch.1,(i+1+1+1+1).mem,Num.succ (i+1+1+1+1),Num.succ (i+1+1+1+1+1),?_⟩
  intro l Y R lw fy sub
  exact alternative i ⟨l,lw⟩ ⟨z,o,ez,so,sb⟩ sch fy sub

end IU844
