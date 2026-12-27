import IU222ReturningTests
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q T : Real M → Prop} {X Y : Real M → Real M} {a b c d w : N M}

theorem ratio_flip (p : Region M P) (q : Region M Q) (z : ratio P Q a b) :
    MassLE Q P a b := by
  obtain ⟨i,h⟩ := z
  rintro ⟨j,g⟩
  have u := ratio_later p q h j
  have v := ratio_later q p g i
  rw [comm j i] at v
  exact nlt (ll (wt_monoR _ (.inr (next _))) (ll (.inr v) (wt_monoR _ (.inr (next _))))) u

def History (P : Real M → Prop) (X : Real M → Real M) (w : N M) (s : Real M) :=
  P s ∧ InCyl (X s) w

theorem histD (p : Region M P) (x : SignalD M X) : ChoiceDef M (History P X) :=
  fun i r => (p r).and (inCylD (x r) i)

theorem sureD : Region M (fun _ => True) :=
  fun _ => ((V.const M.empty).eq (V.const M.empty)).congr (fun _ => iff_of_true rfl trivial)

theorem at_history (P : Real M → Prop) (X Y : Real M → Real M) (w v : N M) :
    fibre (History P X w) Y v = Cell P X Y w v := by
  funext s; exact propext and_assoc

def Recurrent (P : Real M → Prop) (X Y : Real M → Real M) (T : Real M → Prop)
    (w a b : N M) (s : Real M) :=
  ∀ i, ∃ j, i ≤ j ∧ forecast P X Y T w (Cyl (Y s) j) a b

def Persistent (P : Real M → Prop) (X Y : Real M → Real M) (T : Real M → Prop)
    (w a b : N M) (s : Real M) :=
  ∃ i, ∀ j, i ≤ j → forecast P X Y T w (Cyl (Y s) j) a b

theorem recurrent_lower (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : Region M T) {s : Real M} (u : Recurrent P X Y T w a b s) :
    Returns (History P X w) (fun _ => True) T Y a b s := by
  intro i
  obtain ⟨j,l,h⟩ := u i
  refine ⟨j,l,?_⟩
  have g : Region M (Cell P X Y w (Cyl (Y s) j)) :=
    fun r => cellDef p x y (Num.const _) (Num.const _) r
  simp only [visit,Weigh,at_history,and_true]
  exact ratio_flip (fun r => (g r).and (t r)) g h

theorem recurrent_upper {s : Real M} (u : ¬Persistent P X Y T w a b s) :
    Returns (History P X w) T (fun _ => True) Y b a s := by
  intro i
  obtain ⟨j,h⟩ := not_forall.mp (fun e => u ⟨i,e⟩)
  refine ⟨j,byContradiction fun e => h (fun v => (e v).elim),?_⟩
  simp only [visit,Weigh,at_history,and_true]
  exact fun v => h (fun _ => v)

theorem no_crossing (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : Region M T) (w : N M) (z : weighted a d < weighted b c) :
    Vanishes (fun s => History P X w s ∧ Recurrent P X Y T w c d s ∧
      ¬Persistent P X Y T w a b s) := by
  rw [wt_comm a,wt_comm b] at z
  have h := returns_exclusive (L:=fun _ => True) ad (fun r => histD p x (Num.const w) r) (fun r => sureD r) t y z
  intro k
  exact (h k).sub fun _ u =>
    ⟨⟨u.1,recurrent_lower p x y t u.2.1,recurrent_upper u.2.2⟩,trivial⟩

end IU222FO.Decode
