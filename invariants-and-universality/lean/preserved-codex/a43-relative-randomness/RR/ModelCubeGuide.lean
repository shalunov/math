import RR.ModelCubePlateau
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

variable {Z B R : Real M} {L : Fn M}
theorem common_exists (s : FixedPoint (lawMap baseTape o) g) (z : Coordinates Z)
    (high : ¬Below Z (record g)) (d : Op M) (q : Listing.run d Z = record g) (l t : N M) :
    ∃ j, Common Z (record g) l t j := by
  let P := fun e j => Affordable Z (record g) e t j
  have h : SeqDef M P := by
    intro Γ A i j a b
    have u := (affordable_test d ident.left (kon t) ident.right).definition (a.cp b) (RV.const Z)
    simpa only [P,lo_cp,hi_cp,q] using u
  have w (i : N M) (_ : i < l) : ∃ j, P i j := by
    obtain ⟨a,v,c⟩ := positive_box s z high i t
    obtain ⟨j,u⟩ := covered_eventually z v
    exact ⟨j,a,u,c⟩
  obtain ⟨v,a⟩ := finite_witness h l w
  obtain ⟨j,b⟩ := finite_bound (look_in v) l
  refine ⟨j,fun i u => ?_⟩
  obtain ⟨w,c,r⟩ := a i u
  exact ⟨_,covered_mono c (b _ u),r⟩

def goodRadius (Z B : Real M) (L : Fn M) (n j : N M) :=
  Common Z B (L n) (S (precision n)) j

theorem positive_guide (s : FixedPoint (lawMap baseTape o) g) (z : Coordinates Z)
    (high : ¬Below Z (record g)) (low : Below (record g) Z)
    (v : Computes (Null M) L) :
    ∃ q : Op M, (∀ n, ∃ j, Hits q Z (cp n j)) ∧
      ∀ n j, Hits q Z (cp n j) ↔ goodRadius Z (record g) L n j := by
  obtain ⟨d,h⟩ := low
  obtain ⟨q,u⟩ := common_test d v
  have e (n j) : Hits q Z (cp n j) ↔ goodRadius Z (record g) L n j := by
    simp only [← u,h,lo_cp,hi_cp,goodRadius]
  refine ⟨q,fun n => ?_,e⟩
  obtain ⟨j,a⟩ := common_exists s z high d h (L n) (S (precision n))
  exact ⟨_,(e n _).mpr a⟩

theorem rounded_plateaus (s : FixedPoint (lawMap baseTape o) g) (u : Brackets f)
    (c : Cube f) (z : Below (record f) R) (high : ¬Below (record f) (record g))
    (low : Below (record g) (record f)) (v : Computes (Null M) L) :
    ∃ (p : Op M) (E t : Real M), Small E ∧
      (∀ x, ¬AllOpen E x → Single (focus p) R x) ∧
      ∀ m, ∃ j, goodRadius (record f) (record g) L m j ∧
        ∀ r, Rounding.Close f (safe (focus p) R t r m) j := by
  obtain ⟨q,a,b⟩ := positive_guide s (coordinates u) high low v
  obtain ⟨p,E,d,h⟩ := choose_rounded u c z a
  obtain ⟨t,_,e⟩ := meet_good d R 0
  have r := fun x h₀ => (h x h₀).1
  refine ⟨p,E,t,d,r,fun m => ?_⟩
  have P : LocalPred M (fun i => Hits q (record f) (cp m i)) :=
    fun i => Consumer.hitsD _ (RV.const _) ((Num.const _).cp i)
  obtain ⟨j,w,k⟩ := Machine.least (P:=fun i => Hits q (record f) (cp m i))
    (P (Num.norm (V.root _))) (a m)
  refine ⟨j,(b _ _).mp w,fun x => safe_all d r e (P:=fun i => Rounding.Close f i j) ?_ x⟩
  intro x l
  obtain ⟨i,y,b₀,c₀⟩ := (h x l).2 m
  apply fit_close u c c₀
  rw [y]
  exact monoS (ll ((total _ _).resolve_right (fun l => k i l b₀)) (.inr (next _)))

end RR.Internal.Cubical
