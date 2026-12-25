import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat

namespace InvariantsUniversality.HomogeneousHost.Fusion
open Set Function TopologicalSpace
open scoped Classical
noncomputable section

abbrev B := ℕ → ℕ
abbrev C := ℕ → Bool

variable {s : B → C} {g : B → ℕ → C}

def Good (s : B → C) (x : B) := ∀ U : Set B, IsOpen U → x ∈ U → ¬ (s '' U).Countable

theorem good_many {U : Set B} (large : ¬ (s '' U).Countable) (c : C) :
    ∃ x ∈ U, Good s x ∧ s x ≠ c := by
  obtain ⟨b,cb,_,hb⟩ := exists_countable_basis B
  let d := {V ∈ b | (s '' V).Countable}
  have small : (⋃ V ∈ d, s '' V).Countable :=
    (cb.mono (show d ⊆ b from fun _ h => h.1)).biUnion (fun _ h => h.2)
  by_contra! bad
  apply large
  apply (small.insert c).mono
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : Good s x
  · exact Or.inl (bad x hx h)
  unfold Good at h
  push Not at h
  obtain ⟨V,hV,xV,sm⟩ := h
  obtain ⟨W,w,xw,wv⟩ := hb.exists_subset_of_mem_open xV hV
  exact Or.inr (mem_biUnion ⟨w,sm.mono (image_mono wv)⟩ (mem_image_of_mem s xw))

structure Box (s : B → C) where
  pt : B
  good : Good s pt
  len : ℕ

def Box.car (b : Box s) : Set B := PiNat.cylinder b.pt b.len

theorem Box.mem (b : Box s) : b.pt ∈ b.car := fun _ _ => rfl

theorem Box.sub {x : B} (hx : Good s x) {U : Set B} (o : IsOpen U) (m : x ∈ U) :
    ∃ b : Box s, b.car ⊆ U := by
  obtain ⟨_, ⟨q,k,rfl⟩, h, sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open m o
  rw [← PiNat.mem_cylinder_iff_eq.mp h] at sub
  exact ⟨⟨x,hx,k⟩,sub⟩

theorem separate (cs : Continuous s) (cg : Continuous g) (a b : Box s) (i : ℕ) :
    ∃ u v : Box s, u.car ⊆ a.car ∧ v.car ⊆ b.car ∧
      ∀ x ∈ u.car, ∀ y ∈ v.car, s x ≠ g y i := by
  have oa : IsOpen a.car := PiNat.isOpen_cylinder .. 
  have ob : IsOpen b.car := PiNat.isOpen_cylinder ..
  obtain ⟨x,hx,hgood,ne⟩ := good_many (a.good _ oa a.mem) (g b.pt i)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  have o₁ := (isOpen_discrete ({s x k} : Set Bool)).preimage ((continuous_apply k).comp cs)
  have o₂ := (isOpen_discrete ({g b.pt i k} : Set Bool)).preimage
    ((continuous_apply k).comp ((continuous_apply i).comp cg))
  obtain ⟨u,hu⟩ := Box.sub hgood (oa.inter o₁) ⟨hx,rfl⟩
  obtain ⟨v,hv⟩ := Box.sub b.good (ob.inter o₂) ⟨b.mem,rfl⟩
  refine ⟨u,v,hu.trans inter_subset_left,hv.trans inter_subset_left,?_⟩
  intro z hz w hw e
  have e₁ : s z k = s x k := (hu hz).2
  have e₂ : g w i k = g b.pt i k := (hv hw).2
  exact hk (e₁.symm.trans ((congrFun e k).trans e₂))

private theorem trim {A : Type} (cs : Continuous s) (cg : Continuous g)
    (T : Finset (A × A × ℕ)) (d : A → Box s) :
    ∃ e : A → Box s, (∀ a, (e a).car ⊆ (d a).car) ∧
      ∀ a b i, (a,b,i) ∈ T → a ≠ b → ∀ x ∈ (e a).car, ∀ y ∈ (e b).car, s x ≠ g y i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨d,fun _ => Subset.rfl,by simp⟩
  | @insert r T _ ih =>
    obtain ⟨a,b,i⟩ := r
    obtain ⟨e,he,h⟩ := ih
    suffices ∃ f : A → Box s, (∀ j, (f j).car ⊆ (e j).car) ∧
        (a ≠ b → ∀ x ∈ (f a).car, ∀ y ∈ (f b).car, s x ≠ g y i) by
      obtain ⟨f,hf,k⟩ := this
      refine ⟨f,fun j => (hf j).trans (he j),?_⟩
      intro a' b' i' mem ne x hx y hy
      rcases Finset.mem_insert.mp mem with eq | t
      · cases eq
        exact k ne x hx y hy
      · exact h _ _ _ t ne x (hf _ hx) y (hf _ hy)
    by_cases ab : a = b
    · exact ⟨e,fun _ => Subset.rfl,fun ne => (ne ab).elim⟩
    obtain ⟨u,v,hu,hv,hh⟩ := separate cs cg (e a) (e b) i
    let f := fun j => if j = a then u else if j = b then v else e j
    refine ⟨f,?_,fun _ => by simpa [f,Ne.symm ab] using hh⟩
    intro j
    unfold f
    split
    · subst j; exact hu
    split
    · subst j; exact hv
    exact Subset.rfl

abbrev Addr (n : ℕ) := Fin n → Bool
def parent {n : ℕ} (a : Addr (n+1)) : Addr n := fun i => a i.castSucc
def addr (x : C) (n : ℕ) : Addr n := fun i => x i.val

private theorem level (cs : Continuous s) (cg : Continuous g) (n : ℕ)
    (d : Addr n → Box s) :
    ∃ e : Addr (n+1) → Box s, (∀ a, (e a).car ⊆ (d (parent a)).car) ∧
      (∀ a, n < (e a).len) ∧
      ∀ a b i, i ≤ n → a ≠ b → ∀ x ∈ (e a).car, ∀ y ∈ (e b).car, s x ≠ g y i := by
  let T := (Finset.univ : Finset (Addr (n+1))) ×ˢ
    ((Finset.univ : Finset (Addr (n+1))) ×ˢ Finset.range (n+1))
  obtain ⟨e,he,h⟩ := trim cs cg T (fun a => d (parent a))
  let f (a : Addr (n+1)) : Box s := ⟨(e a).pt,(e a).good,(e a).len + n + 1⟩
  have hf (a) : (f a).car ⊆ (e a).car :=
    fun _ hx i hi => hx i (by simp only [f]; omega)
  refine ⟨f,fun a => (hf a).trans (he a),fun a => by simp [f],?_⟩
  intro a b i hi ne x hx y hy
  exact h a b i (by simp [T, Nat.lt_succ_of_le hi]) ne x (hf _ hx) y (hf _ hy)

/-- One continuous parametrization simultaneously avoids every equality
    between the selected bit sequence and any entry from another branch. -/
theorem avoid (cs : Continuous s) (cg : Continuous g) (many : ¬ (range s).Countable) :
    ∃ v : C → B, Continuous v ∧ ∀ x y : C, x ≠ y → ∀ i, s (v x) ≠ g (v y) i := by
  obtain ⟨w,_,gw,_⟩ := good_many (s:=s) (U:=univ) (by rwa [image_univ]) (fun _ => false)
  choose step sub len sep using level cs cg
  let D : ∀ n, Addr n → Box s := Nat.rec (motive := fun n => Addr n → Box s)
    (fun _ => ⟨w,gw,0⟩) step
  let box (x : C) n := D n (addr x n)
  have sub' (x : C) (n : ℕ) : (box x (n+1)).car ⊆ (box x n).car :=
    sub n (D n) (addr x (n+1))
  have mono (x : C) : Antitone (fun n => (box x n).car) := antitone_nat_of_succ_le (sub' x)
  let v (x : C) (n : ℕ) := (box x (n+1)).pt n
  have lives (x : C) (m : ℕ) : v x ∈ (box x m).car := by
    intro i hi
    let k := max m (i+1)
    have a : (box x k).pt ∈ (box x m).car := mono x (le_max_left ..) (box x k).mem
    have b : (box x k).pt ∈ (box x (i+1)).car := mono x (le_max_right ..) (box x k).mem
    exact (b i (len i (D i) (addr x (i+1)))).symm.trans (a i hi)
  refine ⟨v,continuous_pi fun n => ?_,?_⟩
  · have ca : Continuous (fun x : C => addr x (n+1)) := continuous_pi fun j => continuous_apply _
    exact (continuous_of_discreteTopology (f := fun a => (D (n+1) a).pt n)).comp ca
  intro x y ne i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let n := max i j
  have a : addr x (n+1) ≠ addr y (n+1) :=
    fun h => hj (congrFun h ⟨j,Nat.lt_succ_of_le (le_max_right ..)⟩)
  exact sep n (D n) _ _ i (le_max_left ..) a _ (lives x (n+1)) _ (lives y (n+1))

#print axioms avoid
end
end InvariantsUniversality.HomogeneousHost.Fusion
