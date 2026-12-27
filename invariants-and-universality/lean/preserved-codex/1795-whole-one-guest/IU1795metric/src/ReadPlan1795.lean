import CountRead1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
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

variable (L : Rules c W N)
variable {F : Type} [Fintype F] [Zero F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}

structure Plan (u₀ : Site W →₀ F) (p : Fin k → ℕ × ℕ)
    (l : Fin k → Finset (Site W)) : Prop where
  used : ∀ j, (l j).Nonempty
  active : ∀ j, l j ⊆ u₀.support
  legal : ∀ j, allowed L (l j)
  width : ∀ j, (l j).card = (p j).2
  degree : ∀ j, ∀ x ∈ l j, L.deg x = (p j).1
  apart : ∀ i j, i ≠ j → Disjoint (l i) (l j)

theorem rowRead {i n s : ℕ} (h : Line L v g (tagPrice (N.tick i) (N.tick n) (N.tick s))) :
    ∃ d ∈ V, pairSet (N.tick i) d ∈ g ∧ L.good (N.tick n) d ∧ Coin V W v d ∧
      Counted V (N.tick s) d ∧ Apart V O g (N.tick i) d := by
  obtain ⟨i',_,n',_,s',_,e,d,hd,t,a,b,z,w⟩ := h
  obtain ⟨p,u⟩ := groundPair_inj e
  obtain ⟨q,r⟩ := groundPair_inj u
  refine ⟨_,hd,(shift p).mpr t,(Relation.congr L.form (c.down L.omega (N.mem _)) hd q (.refl _)).mpr a,
    b,?_,fun j hj ne => w _ hj (fun v => ne (v.trans p.symm))⟩
  simpa only [Counted,Injection,SetFunction,PSet.Mem.congr_right r] using z

theorem readPlan (q : Vector V W N F v) (read : Reads N v u₀)
    (h : Record L v (sheet N p)) : ∃ l, Plan L u₀ p l := by
  obtain ⟨g,_,u⟩ := h
  have h (i : Fin k) := rowRead L (i := i.val) (n := (p i).1) (s := (p i).2) (u _ (seqMem.mpr ⟨i,.refl _⟩))
  choose d hd edge ok coin num pair using h
  choose l hl e using fun i => getCount L (num i) (fun x hx => ((coin i).2 x hx).1)
  refine ⟨l,⟨?_,?_,?_,hl,?_,?_⟩⟩
  · intro i
    obtain ⟨x,hx,_⟩ := (coin i).1
    obtain ⟨j,hj,_⟩ := (e i).1 _ hx
    exact ⟨j,hj⟩
  · intro i x hx
    have z := (coin i).2 _ ((e i).2 x hx)
    exact ptRep x ▸ (onSupport c L.omega q read (repMem x)).mpr z.2
  · exact fun i => ⟨_,N.mem _,_,hd i,ok i,(e i).2⟩
  · exact fun i x hx => (tickEq (L.arity _ _ (ok i) x ((e i).2 _ hx))).symm
  intro i j ne
  exact Finset.disjoint_left.mpr fun x hx hy =>
    pair i _ (N.mem _) (fun b => ne (Fin.ext (tickEq b.symm))) _ (hd j) (edge j) _
      ((e i).2 _ hx) ((e j).2 _ hy)

end IU1795.Ordinary.Fourth
end
