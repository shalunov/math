import RR.ModelOpenLaw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Reading
variable {a r' : Real M} {U : Real M} {b t d L : N M} {P Q : Real M → Prop}

variable {mode : Bool}

open Listing
variable {g : Real M → Real M} {E : Real M}

theorem visible_map (w : Field (fun x => (g x).v)) : MapD (visible g) :=
  fun x => graphD (appendD w x)

/-- On a single large closed domain, every output bit of the actual
appended representative agrees with an open row. The record encodes
conditional masses of these opens, with a uniform positive decoder. -/
theorem reverse_piece (ad : AD M) (w : Field (fun x => (g x).v)) :
    ∃ (U C R : Real M),
      Thin (OpenAt U 0) (S (S 1)) ∧
      (∀ x, ¬OpenAt U 0 x → ∀ i, bit (visible g x) i = 1 ↔ OpenAt C i x) ∧
      (∀ i m x, Trigger R i m x ↔ Above C i x m) ∧
      Thin (fun x => ¬OpenAt U 0 x ∧
        run (decode M) (join R (graph x)) ≠ visible g x) (S (S 1)) := by
  have r : MapD (visible g) := visible_map w
  have d : ChoiceDef M (fun i x => bit (visible g x) i = 1) :=
    fun i x => (bitD (r x) i).eq (Num.const 1)
  obtain ⟨U,C,h,v⟩ := open_rows (P:=fun i x => bit (visible g x) i = 1) ad d (S (S 1))
  obtain ⟨R,t⟩ := marks C
  exact ⟨U,C,R,h,v,t,reverse ad (fun x => (openR U 0 x).neg) r (open_margins v t)⟩

/-- The integrated bank and reverse reading need one common positive
domain. Only the output graph and the input graph occur in the
enumerations, even though C and the domain are not computable. -/
theorem common_piece (ad : AD M) (w : Field (fun x => (g x).v)) (s : Small E)
    (inv : ∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
      degree (g x) = degree (g y)) {T : N M → Real M → Real M}
    (d : FamilyD M T) (n : N M) :
    ∃ (B C R : Real M) (p : Op M),
      Bound B (S 1) ∧ Positive (fun x => ¬OpenAt B (S 1) x) ∧
      (∀ i m x, Trigger R i m x ↔ Above C i x m) ∧
      (∀ x, ¬OpenAt B (S 1) x → ¬AllOpen E x ∧
        (∀ i, bit (visible g x) i = 1 ↔ OpenAt C i x) ∧
        run (decode M) (join R (graph x)) = visible g x) ∧
      ∀ i, i < n → ∀ x, ¬OpenAt B (S 1) x → ¬OpenAt B (S 1) (T i x) →
        degree x = degree (T i x) →
          applyAt p i (visible g x) = visible g (T i x) := by
  obtain ⟨U,C,h,v⟩ := open_rows (P:=fun i x => bit (visible g x) i = 1) ad
    (fun i x => (bitD (visible_map w x) i).eq (Num.const 1)) (S (S (S 1)))
  obtain ⟨R,t⟩ := marks C
  have e := reverse ad (fun x => (openR U 0 x).neg) (visible_map w) (open_margins v t)
  obtain ⟨V,p,b,l,f⟩ := two_endpoints ad w s inv d (S (S (S 1))) n
  have a : Thin (OpenAt V (S (S (S 1)))) (S (S (S 1))) := ⟨V,b,fun _ => id⟩
  obtain ⟨B,u,r⟩ := (h.either a).either e
  have y x (z : ¬OpenAt B (S 1) x) : ¬OpenAt V (S (S (S 1))) x :=
    fun g => z (r _ (.inl (.inr g)))
  refine ⟨B,C,R,p,u,positive_good ⟨B,u,fun _ => not_not.mp⟩,t,?_,
    fun i j x q m => f i j x (y _ q) (y _ m)⟩
  intro x q
  have z : ¬OpenAt U 0 x := fun g => q (r _ (.inl (.inl g)))
  exact ⟨l _ (y _ q),v x z,not_not.mp (fun o => q (r _ (.inr ⟨z,o⟩)))⟩

end Reading
end RR.Internal
