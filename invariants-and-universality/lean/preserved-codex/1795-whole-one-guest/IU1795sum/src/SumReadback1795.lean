import SumTraces1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}

variable {v₀ : Fin k → ℝ}

theorem readSum (eq : n.Equiv (N.tick k)) (seq : Codes L n f v₀)
    (h : TotalOf ops n f d) : L.val d = ∑ i, v₀ i := by
  obtain ⟨m,_,_,g,_,gn,start,last,t⟩ := h
  have read (l : ℕ) (hl : l ≤ k) :
      ∃ a, pairSet (N.tick l) a ∈ g ∧ L.val a = prefixSum v₀ l := by
    induction l with
    | zero => exact ⟨_,start,ops.atZero.trans (initial v₀).symm⟩
    | succ l ih =>
      obtain ⟨x,ex,u⟩ := ih (by omega)
      have hi := (PSet.Mem.congr_right eq).mpr ((N.lt l k).mpr hl)
      obtain ⟨j,hj,next',a,ha,s,b,_,r,y,hy,z,w⟩ := t _ hi
      obtain ⟨y',hy',e,v⟩ := seq.2 ⟨l,hl⟩
      have p := (L.eq ha (typed gn ex).2).mp (unique gn s ex)
      have q := (L.eq hy hy').mp (unique seq.1 z e)
      refine ⟨b,(shift (N.succEq (.refl _) hj next')).mp r,?_⟩
      have add : L.val b = L.val a + L.val y := ops.add.2.2 _ _ _ w
      exact add.trans ((congrArg₂ (· + ·) (p.trans u) (q.trans v)).trans (step v₀ ⟨l,hl⟩).symm)
  obtain ⟨a,u,r⟩ := read k le_rfl
  exact ((L.eq (typed gn last).2 (typed gn u).2).mp
    (unique gn ((shift eq).mp last) u)).trans (r.trans (finalSum _))

theorem prefixSumValue (ops : Operations L) (seq : Codes L n f v₀) (l : ℕ) (hl : l ≤ k) :
    ∃ a ∈ X, L.val a = prefixSum v₀ l := by
  induction l with
  | zero => exact ⟨_,ops.zeroIn,ops.atZero.trans (initial v₀).symm⟩
  | succ l ih =>
    obtain ⟨x,hx,v⟩ := ih (by omega)
    obtain ⟨y,hy,_,u⟩ := seq.2 ⟨l,hl⟩
    obtain ⟨z,hz,h⟩ := (ops.add.2.1.2 _ ((prodPair ops.pairs).mpr ⟨hx,hy⟩)).1
    have add : L.val z = L.val x + L.val y := ops.add.2.2 _ _ _ h
    exact ⟨_,hz,add.trans ((congrArg₂ (· + ·) v u).trans (step v₀ ⟨l,hl⟩).symm)⟩



theorem writeSum (ops : Operations L) (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (eq : n.Equiv (N.tick k)) (seq : Codes L n f v₀) :
    ∃ d ∈ X, TotalOf ops n f d ∧ L.val d = ∑ i, v₀ i := by
  choose a ha p using fun j : Fin (k+1) => prefixSumValue ops seq j.val (Nat.le_of_lt_succ j.isLt)
  obtain ⟨g,hg,gn,edge⟩ := clockGraph c L.omega down L.inside
    (N := N) (.refl (N.tick (k+1))) a ha
  have zero : (a 0).Equiv ops.zero := (L.eq (ha _) ops.zeroIn).mpr
    ((p 0).trans ((initial _).trans ops.atZero.symm))
  refine ⟨_,ha (Fin.last k),⟨_,N.mem _,successor eq,g,hg,gn,?_,
    (shift eq).mpr (edge (Fin.last k)),?_⟩,(p _).trans (finalSum _)⟩
  · exact (PSet.Mem.congr_left (pairSet_congr (.refl _) zero)).mp (edge 0)
  intro i hi
  obtain ⟨j,e⟩ := (ticks down eq).mp hi
  obtain ⟨y,hy,u,v⟩ := seq.2 j
  obtain ⟨z,hz,w⟩ := (ops.add.2.1.2 _ ((prodPair ops.pairs).mpr ⟨ha j.castSucc,hy⟩)).1
  have add : L.val z = L.val (a j.castSucc) + L.val y := ops.add.2.2 _ _ _ w
  have b := (L.eq hz (ha j.succ)).mpr (add.trans
    ((congrArg₂ (· + ·) (p j.castSucc) v).trans ((step v₀ j).symm.trans (p j.succ).symm)))
  exact ⟨_,N.mem _,successor e,_,ha _,(shift e).mpr (edge j.castSucc),_,ha _,edge j.succ,
    _,hy,(shift e).mpr u,(PSet.Mem.congr_left (pairSet_congr (.refl _) b)).mp w⟩

end IU1795.Ordinary.Total
end
