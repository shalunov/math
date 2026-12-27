import OrdinaryPrimeGuests1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Parts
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

variable {S₀ F₀ R₀ T₀ π ρ : S.{u}} {D₁ : DomainsOn V O Θ K}

def Active (I O s B₀ : S.{u}) :=
  (∀ z ∈ B₀, ∃ n ∈ I, ∃ w ∈ O, z.Equiv (pairSet n w)) ∧
  ∀ n w, pairSet n w ∈ B₀ ↔ ∃ x, cell n x w ∈ s

theorem roster (N : Clock O) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (idx : Cells D₁ I W) (hi : I ∈ V)
    (ss : Normalize.sub s W) (fin : FiniteIn V O s) :
    ∃ B₀ ∈ V, FiniteIn V O B₀ ∧ Active I O s B₀ := by
  obtain ⟨k,l,hl,h⟩ := listSupport N down fin
  choose a ha t _ w hw eq using fun i => idx.shape _ (ss _ (hl i))
  obtain ⟨P,hp,p⟩ := c.prod hi ho
  obtain ⟨d,hd,sub,u,r⟩ := rowSupport N c ho down hp (fun i => pairSet (a i) (w i))
    (fun i => (prodPair p).mpr ⟨ha i,hw i⟩)
  refine ⟨_,hd,u,fun _ v => (p _).mp (sub _ v),fun n b => ?_⟩
  rw [r]
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨x,y⟩ := groundPair_inj e
    exact ⟨t i,(PSet.Mem.congr_left ((pairSet_congr (pairSet_congr x (.refl _)) y).trans
      (eq i).symm)).mpr (hl i)⟩
  rintro ⟨x,hx⟩
  obtain ⟨i,v⟩ := h _ hx
  obtain ⟨u,_,j⟩ := cellEq (v.trans (eq i))
  exact ⟨i,pairSet_congr u j⟩

theorem blockSupport (N : Clock O) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (idx : Cells D₁ I W)
    (ss : Normalize.sub s W) (fin : FiniteIn V O s)
    (hn : n ∈ O) (hi : n ∈ I) (sl : Slice V n Θ S₀ F₀) (_hw : w ∈ O) :
    ∃ d ∈ V, Normalize.sub d F₀ ∧ FiniteIn V O d ∧ ∀ t, t ∈ d ↔ cell n t w ∈ s := by
  classical
  obtain ⟨k,l,hl,h⟩ := listSupport N down fin
  choose a _ t _ b _ eq using fun i => idx.shape _ (ss _ (hl i))
  let z := Finset.univ.filter fun i => (a i).Equiv n ∧ (b i).Equiv w
  have active (i) (u : i ∈ z) : cell n (t i) w ∈ s := by
    obtain ⟨x,y⟩ := (Finset.mem_filter.mp u).2
    exact (PSet.Mem.congr_left ((eq i).trans
      (pairSet_congr (pairSet_congr x (.refl _)) y))).mp (hl i)
  obtain ⟨d,hd,q,v,r⟩ := finiteImage N c ho down sl.faces z t (fun i hi' =>
    ((idx.fibre c ho down hn hi sl _ w).mp (ss _ (active _ hi'))).1)
  refine ⟨_,hd,q,v,fun x => ?_⟩
  rw [r]
  constructor
  · rintro ⟨i,u,e⟩
    exact (PSet.Mem.congr_left (pairSet_congr (pairSet_congr (.refl _) e) (.refl _))).mpr
      (active _ u)
  intro p
  obtain ⟨i,v⟩ := h _ p
  obtain ⟨x,y,g⟩ := cellEq (v.trans (eq i))
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.symm,g.symm⟩,y⟩

end IU1795.Ordinary.Parts
end
