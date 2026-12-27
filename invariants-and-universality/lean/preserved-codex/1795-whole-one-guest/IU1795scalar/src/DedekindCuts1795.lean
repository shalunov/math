import RationalClock1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Scalar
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

def Lower (N : Clock O) (x : S.{u}) (l : ℝ) :=
  Normalize.sub x O ∧ ∀ a : ℚ, rat N a ∈ x ↔ (a:ℝ) < l

def Rounded (O Q x : S.{u}) :=
  (∃ i ∈ O, i ∈ x) ∧ (∃ j ∈ O, j ∉ x) ∧
    ∀ i ∈ O, i ∈ x ↔ ∃ j ∈ O, j ∈ x ∧ pairSet i j ∈ Q

variable {l l' : ℝ}

theorem Lower.atRat (h : Lower N a l) {q : ℚ} (e : i.Equiv (rat N q)) :
    i ∈ a ↔ (q:ℝ) < l := (PSet.Mem.congr_left e).trans (h.2 q)

theorem Lower.unique (u : Lower N a l) (v : Lower N a l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  · obtain ⟨q,s,t⟩ := exists_rat_btwn h
    exact (s.not_gt ((u.2 _).mp ((v.2 _).mpr t))).elim
  · exact h
  obtain ⟨q,s,t⟩ := exists_rat_btwn h
  exact (s.not_gt ((v.2 _).mp ((u.2 _).mpr t))).elim

theorem Lower.eq (u : Lower N a l) (v : Lower N b l) : a.Equiv b := by
  apply PSet.Mem.ext
  intro i
  constructor
  · intro h
    obtain ⟨q,e⟩ := enumRat N (u.1 _ h)
    exact (v.atRat e).mpr ((u.atRat e).mp h)
  intro h
  obtain ⟨q,e⟩ := enumRat N (v.1 _ h)
  exact (u.atRat e).mpr ((v.atRat e).mp h)

theorem roundedD (ho : O ∈ V) (hq : Q ∈ V) (h : T c R x) :
    D c R (fun w => Rounded O Q (x w)) :=
  ((con c ho).some ((var c).mem h.wk)).and
    (((con c ho).some ((var c).mem h.wk).neg).and ((con c ho).all (((var c).mem h.wk).bi
      ((con c ho).some (((var c).mem h.wk.wk).and ((con c hq).edge (var c).wk (var c)))))))

theorem rounded (q : RationalOrder V N Q) (u : Lower N a l) : Rounded O Q a := by
  obtain ⟨s,_,hs⟩ := exists_rat_btwn (sub_one_lt l)
  obtain ⟨t,ht,_⟩ := exists_rat_btwn (lt_add_one l)
  refine ⟨⟨_,ratIn N s,(u.2 _).mpr hs⟩,⟨_,ratIn N t,fun h => ht.not_gt ((u.2 _).mp h)⟩,
    fun i hi => ?_⟩
  obtain ⟨r,e⟩ := enumRat N hi
  rw [u.atRat e]
  constructor
  · intro h
    obtain ⟨p,b,d⟩ := exists_rat_btwn h
    exact ⟨_,ratIn N p,(u.2 _).mpr d,(q.read _ _ _ _ e (.refl _)).mpr (by exact_mod_cast b)⟩
  rintro ⟨j,hj,v,w⟩
  obtain ⟨p,f⟩ := enumRat N hj
  exact (Rat.cast_lt.mpr ((q.read _ _ _ _ e f).mp w)).trans ((u.atRat f).mp v)

end IU1795.Ordinary.Scalar
end
