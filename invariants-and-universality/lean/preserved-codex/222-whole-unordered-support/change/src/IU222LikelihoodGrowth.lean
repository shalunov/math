import IU222StripeLikelihood
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}


def Growth (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (r : Real M) :=
  ∀ i, i < n → ∀ a, Excess k f G E n T a i r

theorem growth (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (y : n ≤ pow k) (t : Indices M T) : AE M (Growth k f G E n T) := by
  let J := fun j r => lo j < n → Excess k f G E n T (hi j) (lo j) r
  have q : ChoiceDef M J := fun j r =>
    (j.lo.lt (Num.const _)).imp (excessD h G E n t j.hi j.lo r)
  have v (j) : AE M (J j) := by
    by_cases l : lo j < n
    · let A := fun r => Safe E r → Excess k f G E n T (hi j) (lo j) r
      have a : Region M A := fun r =>
        (clearD acts _ r).imp (excessD h G E n t (Num.const _) (Num.const _) r)
      have w : AE M A := by
        apply (raw_law ad a).mpr
        intro b
        exact (screened_null ad o h y t (hi j) l b).sub fun _ => not_imp.mp
      exact (w.both (safe_code ad o.small).1).imp fun _ e _ => e.1 e.2
    exact ae_all fun _ u => (l u).elim
  apply (codes_ae ad q v).imp
  intro r w i l a
  have z := w (cp i a)
  simp only [J,lo_cp,hi_cp] at z
  exact z l

def Prefix (P : Real M → Prop) (X Y : Real M → Real M) (r y : Real M) (l : N M) (a b : N M) :=
  EventuallyAbove P X Y (digitTest X) (digitQuery 0 l 0 (Cyl r l))
    (Cyl (tag 0) 0) a b y

theorem prefix_mono (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (e : j ≤ l)
    (h : Prefix P X Y r s l a b) : Prefix P X Y r s j a b := by
  obtain ⟨c,d,m,v,g⟩ := h
  refine ⟨c,d,m,v,fun u w => ?_⟩
  obtain ⟨k,t⟩ := g u w
  refine ⟨k,tll t (wt_monoR _ (units_mono ?_ ?_ ?_ k))⟩
  · exact fun z => ((p z).and ((inCylD (x z) (Num.const _)).and
      (inCylD (y z) (Num.const _)))).and (digitTests x (Num.const _) z)
  · exact fun z => ((p z).and ((inCylD (x z) (Num.const _)).and
      (inCylD (y z) (Num.const _)))).and (digitTests x (Num.const _) z)
  rintro z ⟨h,t⟩
  exact ⟨h,(initial_digit _ _ _ _).mpr
    (cyl_eq ((cyl_agree ((initial_digit _ _ _ _).mp t)).mono e))⟩

theorem power_inc (u : a ≤ b) : pow a ≤ pow b := by
  obtain ⟨i,rfl⟩ := IU821FO.apart u
  rw [IU823FO.comm,pow,pow,stretch_assoc]
  exact stretch_mono _ (Sle.mpr (pow_pos i))

theorem block_growth (p : Region M P) (x : SignalD M X) (y : SignalD M Y) {d : N M}
    (v : 0 < d) (h : ∀ a, ∃ l, Prefix P X Y r s l (pow a) (pow l)) (a : N M) :
    ∃ j, Prefix P X Y r s (baseAt 0 d j) (pow a) (pow (baseAt 0 d j)) := by
  obtain ⟨l,u⟩ := h (plus a d)
  let j := block 0 d l
  have g : l < plus (baseAt 0 d j) d := by
    rw [← base_s]
    exact (block_spec v _ _).1
  have q := prefix_mono p x y (block_left v (zle l)) u
  refine ⟨j,above_down q (pow_pos _) ?_⟩
  rw [wt_pow,wt_pow,pow,pow,← stretch_assoc,← stretch_assoc,add_assoc,
    IU823FO.comm d (baseAt 0 d j)]
  exact power_inc (monoR _ (.inr g))

end Likelihood
end IU222FO.Decode
