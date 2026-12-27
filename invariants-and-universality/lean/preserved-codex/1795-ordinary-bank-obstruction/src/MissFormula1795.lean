import EveryArity1795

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

variable {n s f h t a b i u : A → S.{u}}

theorem allV {p : S.{u} × A → Prop} (q : D c (bind m R) p) :
    D c R (fun w => ∀ x ∈ V, p (x,w)) :=
  q.neg.existsV.neg.iff fun _ => by simp

def SliceSpec (V n Θ s f : S.{u}) :=
  FullFunctions V n Θ s ∧ ∀ t ∈ V, t ∈ f ↔ FaceAt V Θ n t

theorem sliceSpecD (ht : Θ ∈ V) (hn : T c R n) (hs : T c R s) (hf : T c R f) :
    D c R (fun w => SliceSpec V (n w) Θ (s w) (f w)) :=
  (allV (((var c).mem hs.wk).bi (functionD hn.wk (con c ht) (var c)))).and
    (allV (((var c).mem hf.wk).bi (faceD c ht hn.wk (var c))))

theorem linkedD (ht : Θ ∈ V) (hk : K ∈ V) (hn : T c R n) (hf : T c R f)
    (hu : T c R u) (hx : T c R x) (ha : T c R a) :
    D c R (fun w => Linked V (n w) Θ K (f w) (u w) (x w) (a w)) :=
  hn.all (hf.wk.some ((deletionD hn.wk.wk (con c ht) hx.wk.wk (var c).wk (var c)).and
    ((con c hk).some ((hu.wk.wk.wk.edge (var c).wk (var c)).and
      (ha.wk.wk.wk.edge (var c).wk.wk (var c))))))

variable (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)

theorem runsD (ht : Θ ∈ V) (hn : T c R n) (hs : T c R s) (hf : T c R f)
    (hh : T c R h) (hw : T c R t) (hu : T c R u) :
    D c R (fun w => Runs H C N (n w) Θ (s w) (f w) (h w) (t w) (u w)) :=
  hs.all (((functionD hn.wk.wk (con c C.kappa) (var c)).and
    ((con c C.reals).some ((hw.wk.wk.wk.edge (var c).wk.wk (var c)).and
      ((linkedD ht C.kappa hn.wk.wk.wk hf.wk.wk.wk hu.wk.wk.wk (var c).wk.wk (var c).wk).and
        (outputD H C N hn.wk.wk.wk hh.wk.wk.wk (var c).wk (var c)))))).existsV)

theorem missedD (ht : Θ ∈ V) (hj : J ∈ V) (hn : T c R n) (hs : T c R s)
    (hf : T c R f) (hw : T c R t) :
    D c R (fun w => Missed H C N (n w) Θ (s w) (f w) J (t w)) :=
  (functionD hs (con c C.reals) hw).and
    ((con c hj).some (((functionD hf.wk.wk (con c C.kappa) (var c)).and
      (runsD H C N ht hn.wk.wk hs.wk.wk hf.wk.wk (var c).wk hw.wk.wk (var c))).existsV)).neg

/-- No old axes and no parameterized list of external charts occur here. -/
def Omits (Θ J n T : S.{u}) :=
  ∃ s ∈ V, ∃ f ∈ V, SliceSpec V n Θ s f ∧ Missed H C N n Θ s f J T

theorem omitsD (c : Frame V m) (ht : Θ ∈ V) (hj : J ∈ V) :
    Relation c (Omits H C N Θ J) := fun n t =>
  ((sliceSpecD ht n.wk.wk (var c).wk (var c)).and
    (missedD H C N ht hj n.wk.wk (var c).wk (var c) t.wk.wk)).existsV.existsV

end IU1795.Ordinary.Transport
end
