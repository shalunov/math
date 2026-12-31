import MartinLR.Recovery.CompactCuts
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

open Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal (Coherent quoteD limitD)
open FirstJump.Majorants.Internal.L2
variable {f : Fn M} {W₀ : Γ → Fn M} {a d q p l : N M} {L : Γ → N M}

variable {Z : N M → Fn M}
variable {H : N M → Real M → N M → Fn M}

def Indexed (M : Model.{u}) (Z : N M → Fn M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M}, Num A I → FnV A (fun t => Z (I t))

def labels (Z : N M → Fn M) (w : N M) :=
  BandCut (Z (lo (lo w))) (lo (hi (lo w))) (hi (hi (lo w))) (hi w)

theorem labelsD (d : Indexed M Z) : ChoiceDef M (labels Z) :=
  fun w x => cutD (d w.lo.lo) w.lo.hi.lo w.lo.hi.hi w.hi x

def valid (Z : N M → Fn M) (x : Real M) :=
  ∀ w, ∃ n, labels Z (cp w n) x

theorem validD (d : Indexed M Z) : Region M (valid Z) := by
  intro Γ A x h
  apply D.allN
  apply D.exN
  exact labelsD d ((Num.norm (V.last A)).up.cp (Num.norm (V.last A.up))) h.up.up

theorem valid_ae (ad : AD M) (d : Indexed M Z) (v : ∀ i, Brackets (Z i))
    (u : ∀ i, Coherent (Z i)) (b : ∀ i, Rounding.Cube (Z i)) : AE (valid Z) := by
  apply ae_all (F:=fun w x => ∃ n, labels Z (cp w n) x) ad
  · intro Γ A i x h a
    apply D.exN
    exact labelsD d (h.up.cp (Num.norm (V.last A))) a.up
  intro w
  simp only [labels,lo_cp,hi_cp]
  exact cut_ae ad (v _) (u _) (b _) _ _

theorem smooth_family (v : ∀ i, Brackets (Z i)) (b : ∀ i, Rounding.Cube (Z i))
    (r : UniformRows (labels Z) (Kept U j))
    (h : ∀ x, Kept U j x → valid Z x) (i : N M) :
    Smooth (Z i) (Kept U j) := by
  apply smooth (v i) (b i)
  · intro a k n
    simpa only [labels,lo_cp,hi_cp] using r (cp (cp i (cp a k)) n)
  intro x l a k
  simpa only [labels,lo_cp,hi_cp] using h x l (cp i (cp a k))

theorem simultaneous (ad : AD M) (a : FirstJump.Coding.Internal.Majorant H)
    (d : Indexed M Z) (v : ∀ i, Brackets (Z i)) (u : ∀ i, Coherent (Z i))
    (b : ∀ i, Rounding.Cube (Z i)) (r : Region M P) (e : AE P) :
    ∃ U : Real M, Budget U ∧ ∀ j, (∀ i, Smooth (Z i) (Kept U j)) ∧
      ∀ h, Kept U j h → P h ∧ ∀ d, S (S (S j)) ≤ d → Controlled H d h := by
  have s : Region M (fun x => valid Z x ∧ P x) := fun x => (validD d x).and (r x)
  obtain ⟨U,w,t⟩ := compact_pieces ad a (labelsD d) s ((valid_ae ad d v u b).both e)
  refine ⟨U,w,fun j => ⟨smooth_family v b (t j).1 (fun x h => ((t j).2 x h).1.1),?_⟩⟩
  exact fun x h => ⟨((t j).2 x h).1.2,((t j).2 x h).2⟩
end MartinLR.Recovery.Hidden
