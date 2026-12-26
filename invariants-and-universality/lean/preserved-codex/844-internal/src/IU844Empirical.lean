import IU844Repeat
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n r h m d : Num A} {b R Y U a p s X E : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800

def Losses (i p a X : M) : Prop :=
  ∀ v, v ∈ᵐ X ↔ v ∈ᵐ i ∧ ∃ y, App p v y ∧ ¬ y ∈ᵐ a

theorem FO.losses (i p : M) : Internal₂ (Losses i p) := by
  intro α a x ha hx
  unfold Losses
  inside

theorem Tokens.rowBound (tu : Tokens R i.val p U) (su : Size U k)
    (mp : Maps p i.val Y) (ar : a ∈ᵐ R) :
    ∃ X, Losses i.val p a X ∧ ∃ d m : Num A, Size X d ∧ i = d+m ∧ pow2 m ≤ k := by
  obtain ⟨X,hX⟩ := A.zf.sep (fun v => ∃ y, App p v y ∧ ¬ y ∈ᵐ a) i.val (by inside)
  have sub : Sub X i.val := fun v h => ((hX v).1 h).1
  obtain ⟨d,sd⟩ := (Size.self i).subset sub
  obtain ⟨B,hB⟩ := A.zf.diff i.val X
  obtain ⟨m,sm,eq⟩ := (Size.self i).diff sd sub hB
  obtain ⟨P,hP⟩ := A.zf.power B
  have sp := sm.power hP
  have dr : Internal₂ (Ordered a) := fun hs hv => FO.ordered (FO.const a) hs hv
  have tt : ∀ s, s ∈ᵐ P → ∃! v, Ordered a s v := by
    intro s _
    obtain ⟨v,ov⟩ := A.zf.ordered a s
    exact ⟨v,ov,fun _ h => A.zf.ordered_unique h ov⟩
  obtain ⟨f,gf,rep⟩ := A.zf.graphOf _ P dr tt
  refine ⟨X,hX,d,m,sd,eq,sp.le su ⟨f,⟨gf,?_⟩,?_⟩⟩
  · intro s v ps fv
    refine (tu v).2 ⟨a,s,ar,?_,((rep s v).1 fv).2⟩
    intro x xs
    obtain ⟨xi,nx⟩ := (hB x).1 ((hP s).1 ps x xs)
    obtain ⟨y,xy⟩ := mp.1.total xi
    exact ⟨xi,y,xy,Classical.byContradiction (fun h => nx ((hX x).2 ⟨xi,y,xy,h⟩))⟩
  · exact fun s t v h g => (((rep _ _).1 h).2.inj ((rep _ _).1 g).2).2

theorem Plan.cover (pl : Plan Y R i.val k.val) (le : pow2 (r+r)*k ≤ pow2 i*r) :
    ∃ p, Maps p i.val Y ∧ ∀ a, a ∈ᵐ R →
      ∃ X, Losses i.val p a X ∧ ∃ d : Num A, Size X d ∧ r ≤ d := by
  obtain ⟨p,U,mp,tu,su⟩ := pl
  refine ⟨p,mp,?_⟩
  intro a ar
  obtain ⟨X,l,d,m,sd,eq,bd⟩ := Tokens.rowBound (i := i) (k := k) tu su mp ar
  refine ⟨X,l,d,sd,le_of_not_gt ?_⟩
  intro dr
  have h := (mul_le_mul_of_nonneg_left bd (pow2_pos (r+r)).le).trans le
  rw [eq,pow2_add,pow2_add,mul_assoc,mul_assoc] at h
  have t : pow2 r * (pow2 r * pow2 m) ≤ r * (pow2 r * pow2 m) := by
    refine h.trans ?_
    rw [mul_comm r,mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow2_mono dr.le) (Num.nonneg _)
  exact not_le_of_gt (pow2_large r) (le_of_mul_le_mul_right t (mul_pos (pow2_pos r) (pow2_pos _)))

noncomputable def factor (n : Num A) := spanCount n + spanCount n

theorem factor_pow (n : Num A) : factor n = pow2 (n+1+1+1+1+1) := by
  unfold factor spanCount denominator
  simp only [pow2_next]

theorem factor_pos (n : Num A) : 0 < factor n := add_pos (spanPos n) (spanPos n)

/-- A finite minimax bound with explicit slack. Either there is a strict
legal offer or an empirical sample misses every row on at least a
1/(8*2^(n+2)) fraction of its indices. -/
theorem empirical (sr : Size R r) (yn : InhabitedSet Y) (tb : Two b)
    (no : ¬ MatrixOffer A.w b n.val Y R) :
    ∃ i : Num A, 0 < i ∧ ∃ p, Maps p i.val Y ∧ ∀ a, a ∈ᵐ R →
      ∃ X, Losses i.val p a X ∧ ∃ d : Num A, Size X d ∧ i ≤ factor n*d := by
  by_cases ne : InhabitedSet R
  · obtain ⟨k,plan,le⟩ := sr.repeatBlocks (n := n) tb ne no (r+r)
    obtain ⟨p,mp,cov⟩ := Plan.cover (i := (r+r)*spanCount n) (k := k) (r := r) plan le
    have rp := sr.nonempty.mpr ne
    refine ⟨_,mul_pos (add_pos rp rp) (spanPos n),p,mp,?_⟩
    intro a ar
    obtain ⟨X,l,d,sd,rd⟩ := cov a ar
    refine ⟨X,l,d,sd,?_⟩
    rw [add_mul,mul_comm r]
    exact (show spanCount n*r+spanCount n*r = factor n*r from (add_mul _ _ _).symm).le.trans
      (mul_le_mul_of_nonneg_left rd (factor_pos n).le)
  · obtain ⟨y,yy⟩ := yn
    obtain ⟨p,g,read⟩ := A.zf.constant A.one y
    exact ⟨1,zero_lt_one,p,⟨g,fun i a _ h => ((read i a).1 h).2.symm ▸ yy⟩,
      fun a ar => False.elim (ne ⟨a,ar⟩)⟩

end IU844
