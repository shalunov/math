import BankFailure1795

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

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}

/-- Finite support means a literal internal enumeration by a member of O. -/
def FiniteIn (V O s : S.{u}) := ∃ n ∈ O, ∃ f, Enumerates V n s f

def Sparse (V O W Y a v : S.{u}) :=
  ∃ s ∈ V, Normalize.sub s W ∧ FiniteIn V O s ∧ SetFunction s Y v ∧
    ∀ x ∈ s, pairSet x a ∉ v

theorem finiteD (ho : O ∈ V) (hs : Ordinary.T c R x) :
    D c R (fun w => FiniteIn V O (x w)) :=
  (con c ho).some (((functionD (var c).wk hs.wk.wk (var c)).and
    (hs.wk.wk.all ((var c).wk.wk.some ((var c).wk.wk.edge (var c) (var c).wk)))).existsV)

theorem sparseD (ho : O ∈ V) (hw : W ∈ V) (hy : Y ∈ V) (ha : a ∈ V)
    (u : Ordinary.T c R x) : D c R (fun w => Sparse V O W Y a (x w)) :=
  ((subD (var c) (con c hw)).and ((finiteD ho (var c)).and
    ((functionD (var c) (con c hy) u.wk).and
      ((var c).all (u.wk.wk.edge (var c) (con c ha)).neg)))).existsV

theorem sparseSpace (c : Frame V m) (ho : O ∈ V) (hw : W ∈ V) (hy : Y ∈ V) (ha : a ∈ Y) :
    ∃ U ∈ V, ∀ v, v ∈ U ↔ v ∈ V ∧ Sparse V O W Y a v := by
  obtain ⟨_,hp,p⟩ := c.prod hw hy
  obtain ⟨_,hr,r⟩ := c.power hp
  obtain ⟨U,hU,u⟩ := separate c hr (Sparse V O W Y a)
    (sparseD ho hw hy (c.down hy ha) (var c))
  refine ⟨_,hU,fun v => ?_⟩
  rw [u]
  refine ⟨fun h => ⟨c.down hr h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  obtain ⟨hv,_,_,sub,_,fn,_⟩ := h
  exact (r _ hv).mpr (graphBound fn sub (fun _ t => t) p)

theorem rowSupport (N : Clock O) (c : Frame V m) (ho : O ∈ V) (down : ∀ n ∈ O, Normalize.sub n O)
    (hw : W ∈ V) (l : Digit.{u} k → S.{u}) (hl : ∀ i, l i ∈ W) :
    ∃ s ∈ V, Normalize.sub s W ∧ FiniteIn V O s ∧ (∀ x, x ∈ s ↔ ∃ i, x.Equiv (l i)) := by
  obtain ⟨f,hf,fn,g⟩ := clockGraph c ho down hw (N := N) (.refl (N.tick k))
    (fun i => l ⟨i⟩) (fun i => hl ⟨i⟩)
  obtain ⟨s,hs,sub,en⟩ := Images.ontoRange c (c.down ho (N.mem k)) hw hf fn
  refine ⟨_,hs,sub,⟨_,N.mem k,f,en⟩,fun x => ?_⟩
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := en.2.2 _ h
    obtain ⟨i,r⟩ := (ticks down (N := N) (.refl (N.tick k))).mp hj
    exact ⟨⟨i⟩,unique fn ((shift r).mp e) (g i)⟩
  exact fun ⟨i,e⟩ => (PSet.Mem.congr_left e).mpr (typed en.2.1 (g i.down)).2

theorem onesVector (c : Frame V m) (hy : Y ∈ V) (hb : b ∈ Y) (ne : ¬a.Equiv b)
    (hs : S₀ ∈ V) (sub : Normalize.sub S₀ W) (fin : FiniteIn V O S₀) :
    ∃ v ∈ V, Sparse V O W Y a v ∧ ∀ z, pairSet z b ∈ v ↔ z ∈ S₀ := by
  have r : Relation c (fun _ y => y.Equiv b) :=
    fun _ y => y.eq (con c (c.down hy hb))
  obtain ⟨v,hv,fn,u⟩ := r.graph hs hy (fun _ _ =>
    ⟨⟨_,hb,.refl _⟩,fun _ _ _ _ l g => l.trans g.symm⟩)
  refine ⟨v,hv,⟨S₀,hs,sub,fin,fn,?_⟩,fun z => ?_⟩
  · exact fun _ h p => ne ((u _ h _ (typed fn p).2).mp p)
  exact ⟨fun h => (typed fn h).1,fun h => (u _ h _ hb).mpr (.refl _)⟩

end IU1795.Ordinary.Transport
end
