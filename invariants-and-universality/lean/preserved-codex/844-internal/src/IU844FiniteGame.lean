import IU844FiniteProblem
/-! The elementary matrix problem completely apart from laws and spaces.
Rows are subsets of the length-l binary words. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b n l m W Y P A V U R F G s t code μ z : M}
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

def MatrixOffer (w b n Y R : M) : Prop :=
  ∃ a d q m W N F, Succ n a ∧ Succ a d ∧ q ∈ᵐ w ∧ NExpTwo d q ∧
    m ∈ᵐ w ∧ FuncSpace m b W ∧ N ∈ᵐ w ∧ Equip W N ∧ Maps F W R ∧
    ∀ y, y ∈ᵐ Y → ∃ J j r, MissWords W F y J ∧ j ∈ᵐ w ∧ Equip J j ∧ NMul q j r ∧ r ∈ᵐ N

def MatrixPrice (w b μ d l Y R : M) : Prop :=
  ∃ N W g t Z, N ∈ᵐ w ∧ Sub d N ∧ FuncSpace N b W ∧ WordMap μ N l W Y g ∧
    t ∈ᵐ W ∧ (∀ s, s ∈ᵐ Z ↔ s ∈ᵐ W ∧ PrefixEq t s d) ∧
    ∀ A, A ∈ᵐ R → ∃ X, Sub X W ∧ Injection Z X ∧
      ∀ s y, s ∈ᵐ X → App g s y → ¬ y ∈ᵐ A

/-- Pure combinatorial producer type. In a price the modulus μ and the
exponent d must be independent of the number of columns and of the rows. -/
def FiniteMatrixLemma : Prop :=
  ∀ (M : Type u) [L.Structure M], ZF M → ∀ w : M, Omega w →
    ∀ b, Two b → ∀ n, n ∈ᵐ w →
      ∃ μ m j d, Maps μ w w ∧ m ∈ᵐ w ∧ Succ m j ∧ Succ j d ∧
        ∀ l Y R, l ∈ᵐ w → FuncSpace l b Y → (∀ A, A ∈ᵐ R → Sub A Y) →
          MatrixOffer w b n Y R ∨ MatrixPrice w b μ d l Y R

def Foot (Y l V A : M) : Prop :=
  ∀ y, y ∈ᵐ A ↔ y ∈ᵐ Y ∧ ∃ t, t ∈ᵐ V ∧ PrefixEq y t l

def MatrixRows (c Y P l R : M) : Prop :=
  ∀ A, A ∈ᵐ R ↔ ∃ V, V ∈ᵐ P ∧ UniformAt c V l ∧ Foot Y l V A

theorem FO.foot (Y l : M) : Internal₂ (Foot Y l) := by
  intro α v a hv ha
  unfold Foot
  repeat' first | apply FO.pref | in_step

theorem FO.uniformAt (c l : M) : Internal₁ (fun V => UniformAt c V l) := by
  intro α V hv
  unfold UniformAt
  repeat' first | apply FO.pref | in_step

theorem ZF.rows (zf : ZF M) (c Y P l : M) : ∃ R, MatrixRows c Y P l R := by
  obtain ⟨Q,hQ⟩ := zf.power Y
  obtain ⟨R,hR⟩ := zf.sep (fun A => ∃ V, V ∈ᵐ P ∧ UniformAt c V l ∧ Foot Y l V A) Q (by
    repeat' first | apply FO.foot | apply FO.uniformAt | in_step)
  refine ⟨R,fun A => (hR A).trans ⟨And.right,fun p => ⟨(hQ A).2 ?_,p⟩⟩⟩
  obtain ⟨_,_,_,h⟩ := p
  exact fun y ya => ((h y).1 ya).1

theorem MatrixRows.sub (r : MatrixRows c Y P l R) : ∀ A, A ∈ᵐ R → Sub A Y := by
  intro A ar
  obtain ⟨_,_,_,h⟩ := (r A).1 ar
  exact fun y ya => ((h y).1 ya).1

theorem Foot.mem (h : Foot Y l V A) (cv : Sub V c) (un : UniformAt c V l)
    (sy : s ∈ᵐ Y) (tc : t ∈ᵐ c) (st : PrefixEq s t l) : s ∈ᵐ A ↔ t ∈ᵐ V := by
  refine ⟨fun p => ?_,fun tv => (h s).2 ⟨sy,t,tv,st⟩⟩
  obtain ⟨_,u,uv,su⟩ := (h s).1 p
  exact un u t (cv u uv) tc (su.symm.trans st) uv

theorem Foot.unique (p : Foot Y l V A) (q : Foot Y l U A) (zf : ZF M)
    (hw : Omega w) (lw : l ∈ᵐ w) (cb : FuncSpace w b c) (fy : FuncSpace l b Y)
    (cv : Sub V c) (cu : Sub U c) (pv : UniformAt c V l) (pu : UniformAt c U l) :
    V = U := by
  refine zf.ext _ _ ?_
  intro t
  by_cases tc : t ∈ᵐ c
  · obtain ⟨s,ms,st⟩ := zf.initial ((cb t).1 tc) (zf.natSub hw lw)
    have sy := (fy s).2 ms
    exact (p.mem cv pv sy tc st).symm.trans (q.mem cu pu sy tc st)
  · exact iff_of_false (fun h => tc (cv t h)) (fun h => tc (cu t h))

end IU844
