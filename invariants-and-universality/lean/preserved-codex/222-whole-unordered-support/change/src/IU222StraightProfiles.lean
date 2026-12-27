import IU222TwoTapeTest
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

def Straight (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) :=
  ∃ s H, ArrayD M H ∧ H = sampleStream k f G E n T b d L s ∧
    AE M (fun r => ∀ i, i < n → ∀ v, Nonzero d v →
      Close (traceAt k f G E n T b d r i v) (H (L i r)))

def Reference (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (a : N M)
    (s : Real M) := Vanishes (fun r => ¬ Fits k f G E n T b d L a s r)

theorem referenceD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (e : Indices M L) :
    ChoiceDef M (Reference k f G E n T b d L) := by
  intro Γ A a s y u
  apply D.allN
  apply thinD (Num.norm (V.last A))
  exact (fitsD h G E n t b d e y.up.up.up u.up.up.up (RV.view (V.last A.up.up))).neg

theorem straighten (ad : AD M) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T)
    (v : 0 < d) (y : Chart d g) (e : Labeling G E n b d L)
    (m : AE M (fun r => HitsAll L n j r ∧ ∀ i, i < n → L i r < j))
    (u : ∀ a, a < j → ∃ W, StreamD M W ∧ Anchor k f G E n T b d L a W) :
    Straight k f G E n T b d L := by
  let Q := fun a s => a < j → Reference k f G E n T b d L a s
  have q : ChoiceDef M Q := fun a s =>
    (a.lt (Num.const _)).imp (referenceD h G E n t b d e.fixed.1 a s)
  have w (a) : AE M (Q a) := by
    by_cases z : a < j
    · obtain ⟨W,c,p⟩ := u a z
      apply (anchor_fits ad o h l t v y e (m.imp fun _ f => f.1) z c p).imp
      intro s g _
      exact (raw_law ad (fun r => fitsD h G E n t b d e.fixed.1 (Num.const a)
        (RV.const s) r)).mp g
    exact ae_all fun _ r => (z r).elim
  obtain ⟨s,z⟩ := (codes_ae ad q w).choose
  let R := fun a r => a < j → Fits k f G E n T b d L a s r
  have c : ChoiceDef M R := fun a r =>
    (a.lt (Num.const _)).imp (fitsD h G E n t b d e.fixed.1 a (RV.const s) r)
  have O (a) : AE M (R a) := by
    by_cases p : a < j
    · have g : Region M (Fits k f G E n T b d L a s) :=
        fun r => fitsD h G E n t b d e.fixed.1 (Num.const a) (RV.const s) r
      exact ((raw_law ad g).mpr (z a p)).imp fun _ w _ => w
    exact ae_all fun _ r => (p r).elim
  exact ⟨s,_,sample_array h G E n t b d e.fixed.1 s,rfl,
    (m.both (codes_ae ad c O)).imp (fun _ w i p => w.2 _ (w.1.2 i p) i p rfl)⟩

end Directions
end IU222FO.Decode
