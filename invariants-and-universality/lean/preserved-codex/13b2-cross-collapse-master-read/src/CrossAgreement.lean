import CrossEvaluation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {Z : Set M.obj} {p b x y : M.obj}

theorem name_agreement {S : IU11121.Forcing.Order M.toSets}
    (e : Elementary M V) (w : WellFounded V.mem)
    (hc : ∀ p, S.valid p → HC M p) (B : Presentation S) (g : Generic S G)
    (u : ProperName S t) (z : ZFSet.{0}) :
    let W := e.founded w
    (Eval (collapse W '' G) (e.ordinalImage w t) z ↔ z = value W B g t) ∧
    (Eval (collapse W '' G) (collapse W t) z ↔ z = value W B g t) := by
  intro W
  have l := eval_image W B g (e.ordinalImage w) (e.on_ordered w)
    (fun _ h => e.unfolds w (h.flat W)) (fun _ h => e.agree_hc w (hc _ h)) u
  have r := eval_image W B g (collapse W) (ordered W) (fun t _ => members W t)
    (fun _ _ => rfl) u
  exact ⟨⟨fun h => eval_unique h l,fun h => h.symm ▸ l⟩,⟨fun h => eval_unique h r,fun h => h.symm ▸ r⟩⟩

theorem two_collapses (e : Elementary M V) (w : WellFounded V.mem)
    (B : Presentation (tripleOrder A)) (g : Generic (tripleOrder A) G)
    (u : ProperName (tripleOrder A) t) (z : ZFSet.{0}) :
    let W := e.founded w
    (Eval (collapse W '' G) (e.ordinalImage w t) z ↔ z = value W B g t) ∧
    (Eval (collapse W '' G) (collapse W t) z ↔ z = value W B g t) :=
  name_agreement e w (fun _ h => hc_triple (e.founded w) h) B g u z

theorem master_names {U : V.obj} (c : Copy M V U) (w : WellFounded V.mem)
    (B : Stock V) (name : EdgeName A N) (start : Triple A x)
    (S : Presentation (tripleOrder A)) (R : Presentation (tripleOrder B)) :
    let e := c.inclusion
    ∃ m, IU11121.Forcing.Refines (tripleOrder B) m (e.j x) ∧
      ∃ (G : Set M.obj) (g : Generic (first M) G), PacketReflection e A B N g →
        ∀ {Z : Set V.obj} (z : Generic (tripleOrder B) Z), m ∈ Z →
          ∃ (Y : Set M.obj) (k : Generic (tripleOrder A) Y), x ∈ Y ∧
            (∀ y, Triple A y → (e.j y ∈ Z ↔ y ∈ Y)) ∧
            ∀ t, Hereditary (tripleOrder A) t →
              value w R z (e.j t) = value (c.founded w) S k t := by
  intro e
  obtain ⟨m,f,G,g,d⟩ := master_triples c w B name start
  refine ⟨m,f,G,g,?_⟩
  intro transfer Z z hm
  obtain ⟨Y,k,h,b⟩ := d transfer z hm
  exact ⟨Y,k,h,b,fun _ l => value_transfer (c.founded w) S k w R z e b l⟩

end IU13B2.Dyadic.Cross
