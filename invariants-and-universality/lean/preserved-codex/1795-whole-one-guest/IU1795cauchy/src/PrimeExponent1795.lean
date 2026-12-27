import EmbeddingRestriction1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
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

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
variable {C₀ : S.{u}} (q : Seqs p C₀)
variable (L : Classes p q X)

def Multiple (d : Weight.Raw.{u}) (a : S.{u}) : ℕ → S.{u} → Prop
  | 0, x => x.Equiv d.e
  | n+1, x => ∃ y ∈ d.X, Multiple d a n y ∧ d.times y a x

def Killed (d : Weight.Raw.{u}) (n : ℕ) :=
  ∀ a ∈ d.X, Multiple d a n d.e ∧ ∀ x, Multiple d a n x → x.Equiv d.e

theorem multiple (ha : a ∈ U) (n : ℕ) :
    (∃ x, Multiple (tuple U e A₁ I o Z δ) a n x) ∧
      ∀ x, Multiple (tuple U e A₁ I o Z δ) a n x ↔ x ∈ U ∧ p.val x = n • p.val a := by
  induction n with
  | zero =>
    refine ⟨⟨e,.refl _⟩,fun x => ?_⟩
    rw [Multiple,zero_smul,← p.zero]
    exact ⟨fun h => ⟨(PSet.Mem.congr_left h).mpr p.unit,
      (p.same _ ((PSet.Mem.congr_left h).mpr p.unit) _ p.unit).mp h⟩,
      fun ⟨hx,v⟩ => (p.same _ hx _ p.unit).mpr v⟩
  | succ n ih =>
    obtain ⟨⟨y,h⟩,t⟩ := ih
    obtain ⟨hy,v⟩ := (t _).mp h
    obtain ⟨x,_,u⟩ := (p.sum.2 _ ((prodPair p.pairs).mpr ⟨hy,ha⟩)).1
    refine ⟨⟨x,y,hy,h,u⟩,fun z => ?_⟩
    rw [Multiple,succ_nsmul]
    constructor
    · rintro ⟨d,_,l,k⟩
      exact ⟨(sumTyped p k).2.2,by rw [p.addition _ _ _ k,((t _).mp l).2]⟩
    rintro ⟨hz,r⟩
    exact ⟨y,hy,h,(sumIff p hy ha hz).mpr (by rw [v,r])⟩

include p in
theorem killed (n : ℕ) (h : ∀ x ∈ U, n • p.val x = 0) :
    Killed (tuple U e A₁ I o Z δ) n := by
  intro a ha
  have t := (multiple (o := o) p ha n).2
  exact ⟨(t _).mpr ⟨p.unit,p.zero.trans (h _ ha).symm⟩,fun x u =>
    (p.same _ ((t _).mp u).1 _ p.unit).mpr (((t _).mp u).2.trans ((h _ ha).trans p.zero.symm))⟩

theorem liftExponent (n : ℕ) (h : ∀ x ∈ U, n • p.val x = 0) (a) (ha : a ∈ X) :
    n • L.val a = 0 := by
  obtain ⟨f,hf⟩ := L.repr _ ha
  obtain ⟨u,v⟩ := (L.mem _ ha _).mp hf
  have cont (m : ℕ) : Tendsto (fun i => m • sample p (q.fn _ u) i) atTop (𝓝 (m • q.lim f)) := by
    induction m with
    | zero => simp only [zero_smul]; exact tendsto_const_nhds
    | succ m ih => simp only [succ_nsmul]; exact ih.add (q.tends _ u)
  have seq : (fun i => n • sample p (q.fn _ u) i) = fun _ => 0 :=
    funext fun i => h _ (atEdge N (q.fn _ u) i).1
  have t := cont n
  rw [seq] at t
  rw [v]
  exact tendsto_nhds_unique t tendsto_const_nhds

end IU1795.Ordinary.Cauchy
end
