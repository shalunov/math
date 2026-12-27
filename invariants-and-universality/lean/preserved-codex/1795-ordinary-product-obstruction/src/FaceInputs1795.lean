import BankOmission1795

/-! Recover the literal argument graph of every site from one internal
assignment. Apply the lower bound to obtain a disagreeing bit. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {J F W table : S.{u}} {L : List S.{u}}

theorem anyFinite [Fintype I] {p : I → A → Prop} (hp : ∀ i, D c R (p i)) :
    D c R (fun w => ∃ i, p i w) := by
  classical
  have h (s : Finset I) : D c R (fun w => ∃ i ∈ s, p i w) := by
    induction s using Finset.induction_on with
    | empty =>
      let i := Classical.arbitrary I
      exact ((hp i).and (hp i).neg).iff fun _ => by simp
    | @insert i s _ ih => exact ((hp i).or ih).iff fun _ => by simp
  exact (h Finset.univ).iff fun _ => by simp

def slot (X : I → Type u) (M : Hull.{u}) (x : Tuple (Axes X M)) (i : I) :=
  key M (tag X (forget X x) i)

theorem DomainsIn.faceMem (d : DomainsIn V θ v) (x : Tuple (Axes X M)) (i : I) :
    slot X M x i ∈ axisSet M (TaggedFace X) :=
  (d.exact.faces _).mpr ⟨tag (Axes X M) x i,.refl _⟩

theorem DomainsIn.pos (d : DomainsIn V θ v) (i : I) :
    key M i ∈ axisSet M I := (d.exact.positions _).mpr ⟨i,.refl _⟩

theorem DomainsIn.input [Fintype I] (d : DomainsIn V θ v) (c : Frame V m)
    (hk : segment M κ ∈ V) (hf : F ∈ V)
    (funF : SetFunction (axisSet M (TaggedFace X)) (segment M κ) F)
    (x : Tuple (Axes X M)) : ∃ t ∈ v.args, Hosts.linked X M κ F t (forget X x) := by
  let r (i b : S.{u}) := ∃ j : I, i.Equiv (key M j) ∧ pairSet (slot X M x j) b ∈ F
  have rel : Relation c r := by
    intro A R i b u w
    exact anyFinite (p := fun j z => (i z).Equiv (key M j) ∧ pairSet (slot X M x j) (b z) ∈ F)
      fun j => (u.eq (con c (c.down d.positions (d.pos j)))).and
        ((con c hf).edge (con c (c.down d.faces (d.faceMem x j))) w)
  have total : MapsTo (axisSet M I) (segment M κ) r := by
    intro i hi
    obtain ⟨j,ej⟩ := (d.exact.positions _).mp hi
    obtain ⟨b,hb,e⟩ := (funF.2 _ (d.faceMem x j)).1
    refine ⟨⟨b,hb,j,ej,e⟩,?_⟩
    rintro y hy z hz ⟨p,ep,uy⟩ ⟨q,eq,uz⟩
    have h := d.distinct p q (ep.symm.trans eq)
    subst q
    exact (funF.2 _ (d.faceMem x p)).2 y hy z hz uy uz
  obtain ⟨t,ht,g,k⟩ := rel.graph d.positions hk total
  refine ⟨t,(d.exact.arguments _ ht).mpr g,fun i => ?_⟩
  obtain ⟨b,hb,e⟩ := (funF.2 _ (d.faceMem x i)).1
  exact ⟨b,hb,e,(k _ (d.pos i) _ hb).mpr ⟨i,.refl _,e⟩⟩

namespace Hosts
variable {H : Hosts V} {C : Coding V (segment M ℵ₀) (segment M κ) Rl}

/-- The site, its shared labels, input graph, table value and disagreeing
ordinary coordinate are exposed without a graph-existence assumption. -/
theorem Miss.disagree [Fintype I] (b : H.Miss C L v J W table) (d : DomainsIn V θ v)
    (c : Frame V m) {host : S.{u}} (hh : host ∈ J) (hf : F ∈ V)
    (f : SetFunction (axisSet M (TaggedFace X)) (segment M κ) F) :
    ∃ x : Tuple (Axes X M), ∃ t ∈ v.args, ∃ y ∈ v.reals,
      pairSet (key M (coord X (forget X x))) y ∈ table ∧
      linked X M κ F t (forget X x) ∧
      ∃ k ∈ segment M ℵ₀, ¬(k ∈ y ↔ H.read C L host t k) := by
  by_contra fail
  apply b.blocked _ hh _ hf f
  intro x
  obtain ⟨t,ht,l⟩ := d.input c C.kappa hf f x
  have u := (d.exact.points (key M (coord X (forget X x)))).mpr ⟨x,.refl _⟩
  obtain ⟨y,hy,e⟩ := (b.graph.2.2 _ u).1
  refine ⟨t,ht,y,hy,e,l,fun k hk => ?_⟩
  by_contra no
  exact fail ⟨x,t,ht,y,hy,e,l,k,hk,no⟩

end Hosts

end IU1795.Ordinary
end
