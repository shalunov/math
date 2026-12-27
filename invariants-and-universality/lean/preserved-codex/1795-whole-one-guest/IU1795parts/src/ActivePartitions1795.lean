import PartitionExtension1795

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

def Both (V n Θ S₀ T₀ w F₀ d : S.{u}) :=
  ∃ small ∈ V, ∃ all ∈ V,
    (∀ π, π ∈ small ↔ (π ∈ V ∧ Packing V n Θ S₀ T₀ w d π) ∧ Covers d π) ∧
    (∀ π, π ∈ all ↔ (π ∈ V ∧ Packing V n Θ S₀ T₀ w F₀ π) ∧ Covers F₀ π) ∧
    (∃ π, π ∈ small) ∧
    (∀ π ∈ all, ∃ ρ ∈ small, Traces d π ρ) ∧
    (∀ π ∈ small, ∃ ρ ∈ all, ∀ e, e ∈ ρ ↔ e ∈ π ∨ Extra F₀ π e)

theorem both (N : Clock O) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (ht : Θ ∈ V) (hn : n ∈ O) (hw : w ∈ O)
    (sl : Slice V n Θ S₀ F₀) (table : T₀ ∈ V)
    (hd : d ∈ V) (sub : Normalize.sub d F₀) : Both V n Θ S₀ T₀ w F₀ d := by
  obtain ⟨a,ha,u⟩ := partitions c ht (c.down ho hn) sl.sites table (c.down ho hw) hd
  obtain ⟨b,hb,v⟩ := partitions c ht (c.down ho hn) sl.sites table (c.down ho hw) sl.faces
  refine ⟨_,ha,_,hb,u,v,?_,?_,?_⟩
  · have nil (x) (h : x ∈ N.tick 0) : False := by
      obtain ⟨i,_⟩ := (ticks down (.refl _)).mp h
      exact Fin.elim0 i
    have empty : Packing V n Θ S₀ T₀ w d (N.tick 0) :=
      ⟨fun _ h => (nil _ h).elim,fun _ h => (nil _ h).elim⟩
    obtain ⟨ρ,r,p,w,_⟩ := extend c hd (fun _ h => h) (c.down ho (N.mem 0)) empty
    exact ⟨_,(u _).mpr ⟨⟨r,p⟩,w⟩⟩
  · intro π h
    obtain ⟨⟨hp,p⟩,w⟩ := (v _).mp h
    obtain ⟨ρ,r,s,q,t⟩ := restrict c hd sub hp p w
    exact ⟨_,(u _).mpr ⟨⟨r,s⟩,q⟩,t⟩
  intro π h
  obtain ⟨⟨hp,p⟩,_⟩ := (u _).mp h
  obtain ⟨ρ,r,s,q,t⟩ := extend c sl.faces sub hp p
  exact ⟨_,(v _).mpr ⟨⟨r,s⟩,q⟩,t⟩

theorem actualPartitions (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (ht : Θ ∈ V) (b : TableBank H C N Θ J I Z R₀ bank) (idx : Cells D₁ I W)
    (ss : Normalize.sub s W) (fin : FiniteIn V O s) :
    ∃ B₀ ∈ V, FiniteIn V O B₀ ∧ Active I O s B₀ ∧
      ∀ n w, pairSet n w ∈ B₀ → ∃ T₀, pairSet n T₀ ∈ bank ∧
        ∃ S₀ F₀, Slice V n Θ S₀ F₀ ∧ ∃ d ∈ V, FiniteIn V O d ∧
          (∀ t, t ∈ d ↔ cell n t w ∈ s) ∧ Both V n Θ S₀ T₀ w F₀ d := by
  obtain ⟨B₀,hB,hf,z⟩ := roster N c C.omega down idx b.candidates.indices ss fin
  refine ⟨_,hB,hf,z,fun n w e => ?_⟩
  obtain ⟨x,hx⟩ := (z.2 _ _).mp e
  obtain ⟨hi,_,hw⟩ := (idx.read _ _ _).mp (ss _ hx)
  have hn := ((b.candidates.arities _).mp hi).1
  obtain ⟨T₀,hT,u⟩ := (b.fn.2 _ hi).1
  obtain ⟨S₀,F₀,sl,_⟩ := slices c D₁ C.omega down hn
  obtain ⟨d,hd,h,fin',r⟩ := blockSupport N c C.omega down idx ss fin hn hi sl hw
  exact ⟨_,u,_,_,sl,_,hd,fin',r,both N c C.omega down ht hn hw sl
    (c.down b.candidates.tables hT) hd h⟩

end IU1795.Ordinary.Parts
end
