import MartinLR.Recovery.SignedCone
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading Listing.Lottery.Shift
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

def UniformRows (F : N M → Real M → Prop) (K : Real M → Prop) :=
  ∀ i, ∃ n, ∀ x y, K x → K y → Agree x y n → (F i x ↔ F i y)

theorem uniformD (d : ChoiceDef M F) (v : RV A X) (j : Num A J) :
    D A (fun z => UniformRows F (fun h => ¬OpenAt (X z) (J z) h)) := by
  apply D.allN
  apply D.exN
  apply allR
  apply allR
  let i := (Num.norm (V.last A)).up.up.up
  let n := (Num.norm (V.last A.up)).up.up
  let x := (RV.view (V.last A.up.up)).up
  let y := RV.view (V.last A.up.up.up)
  exact (openD v.up.up.up.up j.up.up.up.up x).neg.imp
    ((openD v.up.up.up.up j.up.up.up.up y).neg.imp
      ((agreeD x y n).imp ((d i x).iff (d i y))))

theorem uniform_rows (a : ∀ t, ¬OpenAt U j t → ∀ i, F i t ↔ OpenAt V i t)
    (b : ∀ t, ¬OpenAt U j t → ∀ i, ¬F i t ↔ OpenAt W i t) :
    UniformRows F (fun t => ¬OpenAt U j t) := by
  intro i
  let H := fun n x => stage U j n x ∨ stage V i n x ∨ stage W i n x
  have d : ChoiceDef M H := fun n x =>
    (stageD (RV.const _) (Num.const _) n x).or ((stageD (RV.const _) (Num.const _) n x).or
      (stageD (RV.const _) (Num.const _) n x))
  have l (n) : Local n (H n) := fun _ _ e =>
    Or.imp (stageL _ _ _ _ _ e) (Or.imp (stageL _ _ _ _ _ e) (stageL _ _ _ _ _ e))
  have v (m n) (p : m ≤ n) (x) : H m x → H n x :=
    Or.imp (stage_mono p _) (Or.imp (stage_mono p _) (stage_mono p _))
  have e (x) : ∃ n, H n x := by
    by_cases u : OpenAt U j x
    · obtain ⟨n,w⟩ := (covered ..).mp u
      exact ⟨n,.inl w⟩
    by_cases t : F i x
    · obtain ⟨n,w⟩ := (covered ..).mp ((a x u i).mp t)
      exact ⟨n,.inr (.inl w)⟩
    obtain ⟨n,w⟩ := (covered ..).mp ((b x u i).mp t)
    exact ⟨n,.inr (.inr w)⟩
  obtain ⟨n,t⟩ := bounded_stage d l v e
  refine ⟨n,fun x y r s p => ?_⟩
  rcases (t x).resolve_left (fun q => r (stage_open _ q)) with q | q
  · exact iff_of_true ((a x r i).mpr (stage_open _ q))
      ((a y s i).mpr (stage_open _ (stageL _ _ _ _ _ p q)))
  exact iff_of_false ((b x r i).mpr (stage_open _ q))
    ((b y s i).mpr (stage_open _ (stageL _ _ _ _ _ p q)))

def Fits (F G : N M → Real M → Prop) (j : N M) (U : Real M) :=
  Cost (G j) (S j) U ∧ UniformRows F (fun h => ¬OpenAt U (S j) h)

theorem fitsD (d : ChoiceDef M F) (g : ChoiceDef M G) : ChoiceDef M (Fits F G) :=
  fun j x => (costD g j j.s x).and (uniformD d x j.s)

theorem piece (ad : AD M) (d : ChoiceDef M F) (j : N M)
    (h : Thin (G j) (S (S j))) : ∃ U, Fits F G j U := by
  obtain ⟨B,V,v,a⟩ := open_rows ad d (S (S (S j)))
  obtain ⟨C,W,w,b⟩ := open_rows (P:=fun i x => ¬F i x) ad (fun i x => (d i x).neg)
    (S (S (S j)))
  obtain ⟨U,l,t⟩ := h.either (v.either w)
  exact ⟨U,⟨l,fun x r => t x (.inl r)⟩,
    uniform_rows (V:=V) (W:=W) (fun x r => a x (fun p => r (t x (.inr (.inl p)))))
      (fun x r => b x (fun p => r (t x (.inr (.inr p)))))⟩
end MartinLR.Recovery.Hidden
