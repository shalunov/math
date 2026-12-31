import MartinLR.Recovery.HiddenPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Listing.Lottery.Shift

def insert (h v : Real M) := join (join (evenPart v) h) (oddPart v)

theorem insertD (a : RV A X) (b : RV A Y) :
    RV A (fun z => insert (X z) (Y z)) := ((evenD b).join a).join (oddD b)

theorem insert_join (h w u : Real M) : insert h (join w u) = join (join w h) u := by
  rw [insert,even_join,odd_join]

theorem section_ae (ad : AD M) (d : Region M P) (p : AE P) :
    AE (fun h => AE (fun v => P (insert h v))) := by
  have t : Region M (fun m => AE (fun u => P (join m u))) := by
    intro Γ A x a
    apply aeD
    exact d (a.up.up.up.join (RV.view (V.last _)))
  have y := fubini_out true ad t (fubini_out false ad d p)
  apply y.mono
  intro h e
  apply fubini_in (P:=fun v => P (insert h v)) false ad (fun v => d (insertD (RV.const _) v))
  change AE (fun w => AE (fun u => P (insert h (join w u))))
  simp only [insert_join]
  exact e

theorem ae_all (ad : AD M) (d : ChoiceDef M F) (e : ∀ i, AE (F i)) :
    AE (fun t => ∀ i, F i t) := by
  intro k
  apply (thin_sum (k:=k) (F:=fun i t => ¬F i t) ad (fun i t => (d i t).neg)
    (fun i => e i _)).sub
  exact fun _ h => Classical.not_forall.mp h

theorem ae_exhaust (ad : AD M) (d : ChoiceDef M F) (g : nested F)
    (e : AE (discarded F)) (k : N M) : ∃ i, Thin (fun x => ¬F i x) k := by
  obtain ⟨U,b,p⟩ := e (S k)
  let T := fun n x => OpenAt U (S k) x ∨ F n x
  have v : ChoiceDef M T := fun i x => (openD (RV.const _) (Num.const _) x).or (d i x)
  have z : nested T := fun l _ a => a.imp id (g l _)
  have h (x) : ∃ i, T i x := by
    by_cases a : discarded F x
    · obtain ⟨i,u⟩ := a
      exact ⟨i,.inr u⟩
    exact ⟨0,.inl (p x a)⟩
  obtain ⟨i,t⟩ := eventual_all ad v z h (S k)
  have u : Thin (OpenAt U (S k)) (S k) := ⟨U,b,fun _ => id⟩
  exact ⟨i,(u.either t).sub fun _ a => or_iff_not_imp_left.mpr
    fun s w => a (w.resolve_left s)⟩
end MartinLR.Recovery.Hidden
