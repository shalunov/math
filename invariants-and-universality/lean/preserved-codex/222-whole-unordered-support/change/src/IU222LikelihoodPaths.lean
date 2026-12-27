import IU222ConsecutiveDigits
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

def Path (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M) :=
  (∀ a, ∃ l, Prefix P X Y r s l (pow a) (pow l)) ∧
  ∀ m l b, ProductBounds (Part P X Y r s m l) (Part P X Y r s (plus m l) b)
    (Part P X Y r s m (plus l b))

def Paths (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (r : Real M) :=
  ∀ i, i < n → Path (Domain k f n E) (residual k) (observe k f (received G T)) r
    (received G T i r)

theorem paths (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (y : n ≤ pow k) (t : Indices M T) : AE M (Paths k f G E n T) := by
  have p : Region M (Domain k f n E) := domainD h n E
  have a : SignalD M (residual k) := residualD k
  have b : SignalD M (observe k f (received G T)) := observeD h (receivedD G t)
  have j : ChoiceDef M (digitTest (residual k)) := digitTests a
  let Q := fun i r => BayesOn (Domain k f n E) (residual k)
    (observe k f (received G T)) (observe k f (received G T))
    (digitTest (residual k)) (digitTest (residual k)) (install (f i) r)
  have q : ChoiceDef M Q := fun i r => bayesOnD p a b b j j (installD ((FnV.fixed h.1).call i) r)
  have z := (uniform_iff ad h y q).mp (by
    apply (conditional_bayes ad p a b b j j).imp
    intro r w _
    unfold Q
    rwa [chart_round h])
  apply (z.both ((safe_code ad o.small).1.both (growth ad o h y t))).imp
  rintro r ⟨w,l,g⟩ i e
  refine ⟨g i e,?_⟩
  obtain ⟨u,v⟩ := chart_install h (tll e y) r
  have A : Domain k f n E (install (f i) r) := by
    unfold Domain; rw [u,v]; exact ⟨e,l⟩
  intro m l d
  have R := parts_chain (w i e) A m l d
  unfold observe at R
  rwa [u,v] at R

end Likelihood
end IU222FO.Decode
