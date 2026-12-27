import IU222InvariantDistance
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T L : N M → Real M → N M} {f g : Fn M} {a z : N M} {W : Stream M}

def selectAt (n : N M) (L : N M → Real M → N M) (a : N M) (r : Real M) :=
  minim (fun i => i < n ∧ L i r = a)

theorem selectAtD (n : N M) (e : Indices M L) {a : Γ → N M} {r : Γ → Real M}
    (y : Num A a) (v : RV A r) : Num A (fun z => selectAt n L (a z) (r z)) := by
  let i := Num.norm (V.last A)
  exact minD ((i.lt (Num.const _)).and ((e i v.up).eq y.up))

theorem select_at (e : Indices M L) (u : HitsAll L n k r) (v : a < k) :
    selectAt n L a r < n ∧ L (selectAt n L a r) r = a :=
  (min_spec (P:=fun i => i < n ∧ L i r = a)
    (fun i => (i.lt (Num.const _)).and ((e i (RV.const _)).eq (Num.const _))) (u a v)).1

def sampleStream (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (s : Real M)
    (a : N M) : Stream M :=
  traceAt k f G E n T b d s (selectAt n L a s) (tag 1)

def ArrayD (M : Model.{u}) (H : N M → Stream M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {a z j : Γ → N M},
    Num A a → Num A z → Num A j → Num A (fun c => H (a c) (z c) (j c))

theorem sample_array (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (e : Indices M L) (s : Real M) :
    ArrayD M (sampleStream k f G E n T b d L s) :=
  fun a z j => profileD h G E n t b d z j (selectAtD n e a (RV.const _))
    (RV.const _) (RV.const _)

def Fits (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (a : N M)
    (s r : Real M) :=
  ∀ i, i < n → L i r = a → ∀ v, Nonzero d v →
    Close (traceAt k f G E n T b d r i v) (sampleStream k f G E n T b d L s a)

theorem anchor_fits (ad : AD M) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T)
    (v : 0 < d) (y : Chart d g) (e : Labeling G E n b d L)
    (m : AE M (HitsAll L n j)) (u : a < j)
    (c : StreamD M W) (z : Anchor k f G E n T b d L a W) :
    AE M (fun s => AE M (Fits k f G E n T b d L a s)) := by
  have q := straighten_from_anchor ad o h l t v y e c z
  apply (m.both q).imp
  intro s w
  obtain ⟨p,j⟩ := select_at e.fixed.1 w.1 u
  have a₀ : Nonzero d (tag 1) := ⟨0,v,by rw [tag_bit,ite_eq_left (show (0:N M) < 1 from next 0)]⟩
  have z₀ := w.2 _ p j _ a₀
  apply q.imp
  intro r g i f m s y
  exact close_join (traceAtD h G E n t b d _ _ _) (traceAtD h G E n t b d _ _ _) c
    (g _ f m _ y) z₀

end Directions
end IU222FO.Decode
