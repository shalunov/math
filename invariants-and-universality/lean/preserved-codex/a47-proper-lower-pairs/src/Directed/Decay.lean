import Directed.Displace
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

variable {prime : Fn M}

def amount (g : Arithmetic M) (prime : Fn M) (r n : N M) (Y : Real M) (i : N M) :=
  tally g n (observe g prime r i Y)

theorem amountD (g : Arithmetic M) (prime : Fn M) (r n : N M) (Y : Real M)
    (a : Num A p) : Num A (fun z => amount g prime r n Y (p z)) := by
  apply countD
  let w := Num.norm (V.last A)
  exact (wordD g n w).and (observeD g prime r Y a.up w)

theorem halving (c : Cyclic g prime) (v : hi r ≤ 1) (u : Moves g r) (Y : Real M)
    (k : cell r i < n) :
    plus (amount g prime r n Y (S i)) (amount g prime r n Y (S i)) ≤ amount g prime r n Y i := by
  obtain ⟨t,l,p⟩ := u i
  let F := observe g prime r (S i) Y
  let f := imageWord (displace g (cell r i) t) n
  let E := fun z => ∃ w, (Word g n w ∧ F w) ∧ f w = z
  have h := (displace_transport l).reorder n
  have a := tally_card g n (observe_family g prime r Y (S i))
  have b : Card E (amount g prime r n Y (S i)) :=
    a.map h.internal (fun _ _ w y => h.inj _ _ w.1 y.1) (fun _ => Iff.rfl)
  have d := a.add (T:=fun z => (Word g n z ∧ F z) ∨ E z) b (by
    rintro _ q ⟨w,⟨j,o⟩,rfl⟩
    exact (displacement c v l p k j o).2 q.2) (fun _ => Iff.rfl)
  apply d.subset (tally_card g n (observe_family g prime r Y i))
  rintro _ (⟨w,a⟩|⟨w,⟨j,o⟩,rfl⟩)
  · exact ⟨w,fun _ e => a _ (trans e (next _))⟩
  exact ⟨h.into _ j,(displacement c v l p k j o).1⟩

theorem decay (c : Cyclic g prime) (v : hi r ≤ 1) (u : Moves g r) (Y : Real M)
    (k : cell r i < n) : stretch (amount g prime r n Y i) i ≤ totalWords g n := by
  let f := amount g prime r n Y
  apply D.ind (r:=fun i => cell r i < n → stretch (f i) i ≤ totalWords g n) _ _ _ i k
  · let z := Num.norm (V.root M)
    exact ((((Num.const r).cp z).cp (Num.const 0)).lt (Num.const n)).imp
      ((stretchD (amountD g prime r n Y z) z).le (Num.const _))
  · intro _
    rw [stretch_zero]
    exact (tally_card g n (observe_family g prime r Y 0)).subset
      (counted (wordD g n) (word_bound g n)) (fun _ q => q.1)
  intro i ih h
  have p : cell r i < n := llt (cp_mono_left (cp_mono_right (.inr (next _)) r) _) h
  rw [stretch_s,←stretch_add]
  exact ll (stretch_mono _ (halving c v u Y p)) (ih p)

end Product

end Directed
