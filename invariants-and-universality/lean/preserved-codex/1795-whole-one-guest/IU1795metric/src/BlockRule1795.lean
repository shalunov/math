import Distances1795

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

variable {I Z r₀ T S₀ F₀ : S.{u}} {D₁ : DomainsOn V O Θ K}
  {k : ℕ} {l : Digit.{u} k → S.{u}}

def Bundle (O Θ V bank n d : S.{u}) :=
  ∃ T ∈ V, pairSet n T ∈ bank ∧ ∃ s ∈ V, ∃ f ∈ V, SliceSpec V n Θ s f ∧
    ∃ w ∈ O, ∃ t ∈ V, Normalize.sub t f ∧ Piece V n Θ s T w t ∧
      ∀ z ∈ d, ∃ y ∈ t, z.Equiv (cell n y w)

theorem bundleD (c : Frame V m) (ho : O ∈ V) (ht : Θ ∈ V) (hb : bank ∈ V) :
    Relation c (Bundle O Θ V bank) := by
  intro A R x y a b
  exact (((con c hb).edge a.wk (var c)).and
    (((sliceSpecD ht a.wk.wk.wk (var c).wk (var c)).and
      ((con c ho).some (((subD (var c) (var c).wk.wk).and
        ((pieceD ht a.wk.wk.wk.wk.wk (var c).wk.wk.wk (var c).wk.wk.wk.wk (var c).wk (var c)).and
          (b.wk.wk.wk.wk.wk.all ((var c).wk.some ((var c).wk.eq
            ((a.wk.wk.wk.wk.wk.wk.wk.pair (var c)).pair (var c).wk.wk.wk)))))).existsV))).existsV.existsV)).existsV

theorem oneIn (c : Frame V m) (hw : W ∈ V) (h : a ∈ W) :
    ∃ d ∈ V, ∀ x, x ∈ d ↔ x.Equiv a := by
  obtain ⟨d,hd,u⟩ := separate c hw (fun x => x.Equiv a) ((var c).eq (con c (c.down hw h)))
  exact ⟨_,hd,fun x => (u x).trans (and_iff_right_of_imp fun e => (PSet.Mem.congr_left e).mpr h)⟩

theorem cellEq {n' y y' w' : S.{u}} (h : (cell n y w).Equiv (cell n' y' w')) :
    n.Equiv n' ∧ y.Equiv y' ∧ w.Equiv w' := by
  obtain ⟨u,v⟩ := groundPair_inj h
  obtain ⟨x,y⟩ := groundPair_inj u
  exact ⟨x,y,v⟩

theorem siteForm (b : TableBank H C N Θ J I Z r₀ bank) (idx : Cells D₁ I W) (i : Site W) :
    ∃ k, 2 ≤ k ∧ N.tick k ∈ I ∧ ∃ t, pairSet (N.tick k) t ∈ D₁.faces ∧
      ∃ w ∈ O, (rep i).Equiv (cell (N.tick k) t w) := by
  obtain ⟨n,hn,t,face,w,hw,r⟩ := idx.shape _ (repMem i)
  have u := (b.candidates.arities _).mp hn
  obtain ⟨k,e⟩ := N.enum _ u.1
  have p := (N.lt _ _).mp ((PSet.Mem.congr_right e).mp u.2)
  exact ⟨k,p,(PSet.Mem.congr_left e).mp hn,t,(shift e).mp face,_,hw,
    r.trans (pairSet_congr (pairSet_congr e (.refl _)) (.refl _))⟩

end IU1795.Ordinary.Fourth
end
