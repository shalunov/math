import PaddedBasis1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

variable {w u v : A → S.{u}}

theorem subD (a : T c R x) (b : T c R y) :
    D c R (fun t => Normalize.sub (x t) (y t)) :=
  a.all ((var c).mem b.wk)

theorem baseForD (a : T c R x) (b : T c R y) :
    D c R (fun t => BaseFor (x t) (y t)) :=
  (subD b a).and (a.all ((var c).all (b.wk.wk.some
    (((var c).wk.mem (var c)).and (subD (var c) (var c).wk.wk)))))

theorem functionD (a : T c R x) (b : T c R y) (f : T c R z) :
    D c R (fun t => SetFunction (x t) (y t) (z t)) :=
  (f.all (a.wk.some (b.wk.wk.some
    ((var c).wk.wk.eq ((var c).wk.pair (var c)))))).and
    (a.all ((b.wk.some (f.wk.wk.edge (var c).wk (var c))).and
      (b.wk.all (b.wk.wk.all ((f.wk.wk.wk.edge (var c).wk.wk (var c).wk).imp
        ((f.wk.wk.wk.edge (var c).wk.wk (var c)).imp ((var c).wk.eq (var c))))))))

theorem injectionD (a : T c R x) (b : T c R y) (f : T c R z) :
    D c R (fun t => Injection (x t) (y t) (z t)) :=
  (functionD a b f).and (b.all (a.wk.all (a.wk.wk.all
    ((f.wk.wk.wk.edge (var c).wk (var c).wk.wk).imp
      ((f.wk.wk.wk.edge (var c) (var c).wk.wk).imp ((var c).wk.eq (var c)))))))

def Valid (X τ K U f β : S.{u}) :=
  Witness τ K U f ∧ Graph K τ β (pad X U f)

theorem validD (a : T c R x) (b : T c R y) (k : T c R z)
    (i : T c R u) (f : T c R v) (p : T c R w) :
    D c R (fun t => Valid (x t) (y t) (z t) (u t) (v t) (w t)) :=
  ((baseForD b i).and (injectionD i k f)).and ((functionD k b p).and
    (k.all (b.wk.all ((p.wk.wk.edge (var c).wk (var c)).bi
      (padD a.wk.wk i.wk.wk f.wk.wk (var c).wk (var c))))))

def forCode (V K t U f β : S.{u}) :=
  ∃ X ∈ V, ∃ τ ∈ V, Normalize.slot V [false,false] t X ∧
    Normalize.slot V [true,true,false] t τ ∧ Valid X τ K U f β

theorem forCodeD (k : T c R x) (a : T c R y) (i : T c R u) (f : T c R v) (p : T c R w) :
    D c R (fun t => forCode V (x t) (y t) (u t) (v t) (w t)) :=
  ((slotD c [false,false] a.wk.wk (var c).wk).and
    ((slotD c [true,true,false] a.wk.wk (var c)).and
      (validD (var c).wk (var c) k.wk.wk i.wk.wk f.wk.wk p.wk.wk))).existsV.existsV

def pack (U f β : S.{u}) := pairSet (pairSet U f) β

def Candidate (V K t b : S.{u}) :=
  ∃ U ∈ V, ∃ f ∈ V, ∃ β ∈ V, b.Equiv (pack U f β) ∧ forCode V K t U f β

theorem candidateD (c : Frame V m) (hk : K ∈ V) : Relation c (Candidate V K) :=
  fun a b => ((b.wk.wk.wk.eq (((var c).wk.wk.pair (var c).wk).pair (var c))).and
    (forCodeD (con c hk) a.wk.wk.wk (var c).wk.wk (var c).wk (var c))).existsV.existsV.existsV

end IU1795.Ordinary.Weight
end
