import SparseBinary1795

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
  {F : Type} [Fintype F] [Zero F]

theorem pointwiseD (ho : O ∈ V) (hw : W ∈ V) (op : F → F → F)
    (p : Ordinary.T c R x) (q : Ordinary.T c R y) (r : Ordinary.T c R z) :
    D c R (fun s => Pointwise N W op (x s) (y s) (z s)) := by
  exact (con c hw).all ((exFinite (var c) (fun k : F =>
    ((valueD (N := N) ho r.wk (var c) k).bi
      (computesD (N := N) ho op p.wk q.wk (var c) k)).neg)).neg.iff (q := fun t => ∀ i : F, Value N (z t.2) t.1 i ↔ Computes N op (x t.2) (y t.2) t.1 i)
        (fun _ => by simp only [not_exists,not_not]))

def BinaryOn (N : Clock O) (W U₀ : S.{u}) (op : F → F → F) (t z : S.{u}) :=
  ∃ v ∈ U₀, ∃ w ∈ U₀, t.Equiv (pairSet v w) ∧ Pointwise N W op v w z

theorem onPair (N : Clock O) (op : F → F → F) (hv : v ∈ U₀) (hw : w ∈ U₀) :
    BinaryOn N W U₀ op (pairSet v w) t ↔ Pointwise N W op v w t := by
  refine ⟨?_,fun h => ⟨_,hv,_,hw,.refl _,h⟩⟩
  rintro ⟨_,_,_,_,e,h⟩
  obtain ⟨a,b⟩ := groundPair_inj e
  simpa only [Pointwise,Computes,Value,PSet.Mem.congr_right a,PSet.Mem.congr_right b] using h

theorem binaryGraph {P : S.{u}} (c : Frame V m) (ho : O ∈ V) (hw : W ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O)
    (hu : U₀ ∈ V) (h : ∀ x, x ∈ U₀ ↔ x ∈ V ∧ Vector V W N F x)
    (hp : P ∈ V) (sq : rectangle U₀ U₀ P)
    (op : F → F → F) (zero : op 0 0 = 0) :
    ∃ f ∈ V, Graph P U₀ f (BinaryOn N W U₀ op) := by
  have rel : Relation c (BinaryOn N W U₀ op) := fun l r =>
    (con c hu).some ((con c hu).some ((l.wk.wk.eq ((var c).wk.pair (var c))).and
      (pointwiseD ho hw op (var c).wk (var c) r.wk.wk)))
  apply rel.graph hp hu
  intro t ht
  obtain ⟨v,hv,w,hw',e⟩ := (sq _).mp ht
  obtain ⟨z,hz,a,b⟩ := binaryTotal c ho hw down op zero (c.down hu hv)
    (c.down hu hw') ((h _).mp hv).2 ((h _).mp hw').2
  refine ⟨⟨z,(h _).mpr ⟨hz,a⟩,_,hv,_,hw',e,b⟩,?_⟩
  intro l hl r hr pl pr
  have eq (u) (x : u ∈ U₀) (p : BinaryOn N W U₀ op t u) :=
    (onPair N op hv hw').mp ((rel.congr (c.down hp ht) (c.down hu x) e (.refl _)).mp p)
  have l₀ := eq l hl pl
  have r₀ := eq r hr pr
  have L := ((h _).mp hl).2
  have R := ((h _).mp hr).2
  apply PSet.Mem.ext
  exact fun i => ⟨L.sub down R (fun x hx k => ((l₀ x hx k).trans (r₀ x hx k).symm).mp) i,
    R.sub down L (fun x hx k => ((r₀ x hx k).trans (l₀ x hx k).symm).mp) i⟩

end IU1795.Ordinary.Transport
end
