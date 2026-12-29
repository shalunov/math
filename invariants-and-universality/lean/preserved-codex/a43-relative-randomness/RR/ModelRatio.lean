import RR.ModelBlock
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

/-- false bounds mass by 2^-b. true requires a gap of 2^-b from full mass. -/
def Ratio (mode : Bool) (b x y : N M) :=
  if mode then Exit.Gain b y x else stretch x b ≤ y

theorem ratioD {u v : Γ → N M} (mode : Bool) (b : N M)
    (x : Num A u) (y : Num A v) : D A (fun z => Ratio mode b (u z) (v z)) := by
  cases mode
  · exact (stretchD x (Num.const b)).le y
  exact Exit.gainD b y x

theorem add {w x y z : N M} (h : Ratio mode b w x) (j : Ratio mode b y z) :
    Ratio mode b (plus w y) (plus x z) := by
  cases mode
  · change stretch (plus w y) b ≤ _
    rw [stretch_add];exact sum_mono h j
  exact Exit.gain_add h j

theorem stretch_ge (b x : N M) : x ≤ stretch x b := by
  apply D.ind (r:=fun i => x ≤ stretch x i) _ _ _ b
  · exact (Num.const _).le (stretchD (Num.const _) (Num.norm (V.root M)))
  · rw [stretch_zero]; exact refl _
  intro n v
  rw [stretch_s]
  exact ll v (leP _ _)

theorem ratio_zero (mode : Bool) (b y : N M) : Ratio mode b 0 y := by
  cases mode
  · change stretch 0 b ≤ y
    rw [zero_stretch];exact zle _
  change Exit.Gain b y 0
  rw [Exit.Gain,zero_stretch,comm,p0]
  exact stretch_ge b y

theorem scale {x y z : N M} (h : Ratio mode b x y) (e : z ≤ stretch x t) :
    Ratio mode b z (stretch y t) := by
  cases mode
  · change stretch x b ≤ y at h
    change stretch z b ≤ _
    apply ll (stretch_mono _ e)
    rw [stretch_swap]
    exact stretch_mono _ h
  change plus (stretch x b) y ≤ stretch y b at h
  change plus (stretch z b) (stretch y t) ≤ stretch (stretch y t) b
  apply ll (monoL _ (stretch_mono b e))
  rw [stretch_swap x,stretch_swap y,← stretch_add]
  exact stretch_mono _ h

def At (mode : Bool) (U : Real M) (P : Real M → Prop) (b L : N M)
    (a : Real M) (m : N M) :=
  ∃ n, L ≤ n ∧ m ≤ n ∧ Ratio mode b (amt (leftIn U n) a m n) (amt P a m n)

theorem atD {u : Γ → N M} {z : Γ → Real M} (mode : Bool) (U : Real M)
    (p : Region M P) (b L : N M) (a : RV A z) (m : Num A u) :
    D A (fun q => At mode U P b L (z q) (u q)) := by
  apply D.exN
  let n := Num.norm (V.last A)
  exact ((Num.const _).le n).and ((m.up.le n).and
    (ratioD mode b (leftD U a.up m.up n) (amtD p a.up m.up n)))

theorem later (p : Region M P) (q : Local L P)
    (l : L ≤ n) (u : m ≤ n) (h : Ratio mode b (amt (leftIn U n) a m n) (amt P a m n))
    (v : n ≤ t) : Ratio mode b (amt (leftIn U t) a m t) (amt P a m t) := by
  obtain ⟨r,rfl⟩ := apart v
  have e : amt P a m (plus n r) = stretch (amt P a m n) r :=
    size_scale (blockR p _ _) (blockL (q.upward l) _ u) _
  rw [e]
  apply scale h
  rw [amt,amt,← size_scale (blockR (leftR U n) a m) (blockL (leftL U n) _ u)]
  apply size_mono (blockR (leftR _ _) _ _) (blockR (leftR _ _) _ _)
  exact fun x t => ⟨t.1,fun l => t.2 (stage_mono (leP _ _) _ l)⟩

end Reading
end RR.Internal
