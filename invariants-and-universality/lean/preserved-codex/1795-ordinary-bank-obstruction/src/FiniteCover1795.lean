import BankObstruction1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {W U₀ a b d t v w s f : S.{u}}
  {F : Type} [Fintype F]


theorem listSupport (N : Clock O) (down : ∀ n ∈ O, Normalize.sub n O)
    (r : FiniteIn V O s) :
    ∃ k : ℕ, ∃ l : Digit.{u} k → S.{u}, (∀ i, l i ∈ s) ∧
      ∀ x ∈ s, ∃ i, x.Equiv (l i) := by
  obtain ⟨n,hn,f,q⟩ := r
  obtain ⟨k,e⟩ := N.enum _ hn
  have h (i : Digit.{u} k) := (q.2.1.2 _ ((ticks down e).mpr ⟨i.down,.refl _⟩)).1
  choose l u edge using h
  refine ⟨k,l,u,fun x hx => ?_⟩
  obtain ⟨j,hj,m⟩ := q.2.2 x hx
  obtain ⟨i,g⟩ := (ticks down e).mp hj
  exact ⟨⟨i⟩,unique q.2.1 ((shift g).mp m) (edge _)⟩

theorem finiteSubUnion (N : Clock O) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hs : s ∈ V) (u : FiniteIn V O a)
    (r : FiniteIn V O b) (sub : ∀ x ∈ s, x ∈ a ∨ x ∈ b) :
    FiniteIn V O s := by
  classical
  obtain ⟨k,l,_,el⟩ := listSupport N down u
  obtain ⟨j,m,_,em⟩ := listSupport N down r
  let f : Digit.{u} k ⊕ Digit.{u} j → S.{u} := Sum.elim l m
  let I := Finset.univ.filter (fun i => f i ∈ s)
  have h : ∀ i, i ∈ I ↔ f i ∈ s := by simp [I]
  obtain ⟨t,_,z,fin,p⟩ := finiteImage N c ho down hs I f (fun i => (h i).mp)
  have e : s.Equiv t := by
    apply PSet.Mem.ext
    intro x
    refine ⟨fun hx => (p x).mpr ?_,z x⟩
    rcases sub x hx with l|r
    · obtain ⟨i,hx'⟩ := el _ l
      exact ⟨.inl i,(h _).mpr ((PSet.Mem.congr_left hx').mp hx),hx'⟩
    obtain ⟨i,hx'⟩ := em _ r
    exact ⟨.inr i,(h _).mpr ((PSet.Mem.congr_left hx').mp hx),hx'⟩
  simpa only [FiniteIn,Weight.Enumerates,SetFunction,PSet.Mem.congr_right e] using fin

def token (N : Clock O) (i : F) := N.tick (Fintype.equivFin F i).val

theorem tokenIn (N : Clock O) (i : F) : token N i ∈ N.tick (Fintype.card F) :=
  (N.lt _ _).mpr (Fintype.equivFin F i).isLt

theorem tokenInj {i j : F} (h : (token N i).Equiv (token N j)) : i = j :=
  (Fintype.equivFin F).injective (Fin.ext (tickEq h))

theorem tokenOnto (down : ∀ n ∈ O, Normalize.sub n O) (h : t ∈ N.tick (Fintype.card F)) :
    ∃ i : F, t.Equiv (token N i) := by
  obtain ⟨i,e⟩ := (ticks down (.refl _)).mp h
  exact ⟨(Fintype.equivFin F).symm i,by simpa only [token,Equiv.apply_symm_apply]⟩

end IU1795.Ordinary.Transport
end
