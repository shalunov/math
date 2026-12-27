import IU222LabelMarginal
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


def Excess (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (a i : N M) (r : Real M) :=
  ∃ l, Over (Domain k f n E) (residual k) (observe k f (received G T)) a l
    (Cyl r l) (received G T i r)

theorem excessD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    {a i : Γ → N M} {r : Γ → Real M} (c : Num A a) (l : Num A i) (v : RV A r) :
    D A (fun z => Excess k f G E n T (a z) (i z) (r z)) := by
  let j := Num.norm (V.last A)
  exact D.exN (overD (domainD h n E) (residualD k) (observeD h (receivedD G t))
    c.up j (cylD v.up j) (receivedD G t l.up v.up))

def Screened (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (a i : N M) (r : Real M) :=
  Safe E r ∧ ¬ Excess k f G E n T a i r

theorem strip_cell (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (y : n ≤ pow k) (t : Indices M T) (j : i < n) {w : N M}
    (z : Thin (Seen G E n w) (plus (plus k b) (S (S a)))) (l u : N M) :
    Thin (Joint (Screened k f G E n T a i) (fun w r => InCyl (rep G r i) w) w l u)
      (plus b l) := by
  let Y := observe k f (received G T)
  have v : Region M (Test k f G w) := fun r => testD h G (Num.const w) r
  have m := thin_cell ad (domainD h n E) (residualD k) (observeD h (receivedD G t))
    v (fun _ _ => test_measured G T) (test_thin ad o h z) l u
  rw [add_assoc k] at m
  apply tagged_cost_down h (tll j y)
  apply m.sub
  rintro s ⟨e,⟨c,g⟩,q,u₀⟩
  refine ⟨⟨e.symm ▸ j,c⟩,by rw [Test,e]; exact u₀,q,?_⟩
  intro B
  apply g
  refine ⟨l,?_⟩
  rw [observe,e] at B
  rwa [q]

theorem screened_null (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (y : n ≤ pow k) (t : Indices M T) (a : N M) (j : i < n) :
    Vanishes (Screened k f G E n T a i) := by
  let R := Screened k f G E n T a i
  let F := fun w r => InCyl (rep G r i) w
  have p : Region M R := fun r =>
    (clearD acts E r).and (excessD h G E n t (Num.const _) (Num.const _) r).neg
  have d : ChoiceDef M F := fun w r => inCylD (repD G r (Num.const i)) w
  intro b
  obtain ⟨m,u⟩ := uniform_diffusion ad o (plus (plus k (S b)) (S (S a)))
  obtain ⟨l,v⟩ := frequent ad p d m b
  apply v.sub
  intro r e
  have z := u (Cyl (rep G r i) m) ⟨_,rfl⟩
  exact ⟨e,_,⟨rep G r i,rfl⟩,own _ _,strip_cell ad o h y t j z l _⟩

end Likelihood
end IU222FO.Decode
