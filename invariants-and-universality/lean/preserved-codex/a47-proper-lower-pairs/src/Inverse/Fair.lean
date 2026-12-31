import Inverse.Masks
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ : Real M → Prop} {F : N M → Real M → Prop}

theorem flip_cyl (X Z : Real M) (n : N M) :
    Cyl (toggle (sample (Cyl X n)) Z) n = Cyl (toggle X Z) n :=
  (cyl_eq (toggle_local (agreeCyl (sample_mem _)) Z)).symm

theorem flip_size (Z : Real M) (a : Region M D₀) (n : N M) :
    size (fun x => D₀ (toggle x Z)) n ≤ size D₀ n := by
  have d : Region M (fun x => D₀ (toggle x Z)) := fun x => a (toggleD x (RV.const Z))
  let f := fun w => Cyl (toggle (sample w) Z) n
  have i : Inside f :=
    graph_exists (cylD (toggleD (sampleD (Num.norm (V.root M))) (RV.const Z)) (Num.const n))
  apply (size_card d n).le (size_card a n) i
  · rintro _ ⟨x,rfl,h⟩
    exact ⟨toggle x Z,(flip_cyl x Z n),h⟩
  rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ h
  have v := congrArg f h
  simp only [f,flip_cyl,toggle_cancel] at v
  exact v

theorem flip_thin (Z : Real M) (q : Thin D₀ k) : Thin (fun x => D₀ (toggle x Z)) k := by
  obtain ⟨B,b,h⟩ := q
  let H := fun n x => stage B k n (toggle x Z)
  have d : ChoiceDef M H :=
    fun i x => stageD (RV.const B) (Num.const k) i (toggleD x (RV.const Z))
  have l (n) : Local n (H n) :=
    fun x y a => stageL _ _ _ _ _ (toggle_local a Z)
  have t : nested H := fun i x a => stage_mono i _ a
  have v (n) : Thin (H n) k := by
    apply Reading.clopen_thin (n:=n) (fun x => d (Num.const _) x) (l _)
    have p : Thin (stage B k n) k := ⟨B,b,fun x => stage_open x⟩
    exact ll (stretch_mono _ (flip_size Z (stageR B k n) n))
      (clopen_price (stageR _ _ _) (stageL _ _ _) p)
  exact (union_price d t (fun i x u => ⟨i,fun y g => l i x y g u⟩) v).sub
    fun x e => (covered _ _ _).mp (h _ e)

theorem all_fair (ad : AD M) (d : ChoiceDef M F) (w : ∀ i, AE (F i)) :
    AE (fun x => ∀ i, F i x) := by
  intro k
  have g := thin_sum (k:=k) (F:=fun i x => ¬F i x) ad
    (fun i x => (d i x).neg) (fun i => w i _)
  exact g.sub fun _ h => Classical.not_forall.mp h

theorem shares_fair (ad : AD M) (Z : Real M) (d : ChoiceDef M F) (w : ∀ i, AE (F i)) :
    AE (fun P => ∀ i, F i (share P Z i)) :=
  all_fair (F:=fun i P => F i (share P Z i)) ad
    (fun i x => d i (shareD x (RV.const Z) i)) (fun i k => flip_thin (delay Z i) (w i k))

end Inverse
