import MartinLR.Recovery.CutList
open IU16410 IU823FO IU821FO IU8111 IU8114
open Classical RR.Internal RR.Internal.Rounding FirstJump.Coding.Internal
noncomputable section
namespace MartinLR.Recovery.Signed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

def target (d : N M) := S (S (S (plus d (ev d))))
def stateBits (d w : N M) := plus (target d) (spanBits d w)
def baseBits (d w : N M) := S (S (stateBits d w))
def cutoff (d w : N M) := S (baseBits d w)
def precision (d w : N M) := plus (baseBits d w) (cutoff d w)
def samples (d w : N M) := FirstJump.Coding.Internal.exponent (precision d w)

theorem baseD (d : Num A I) (w : Num A J) :
    Num A (fun z => baseBits (I z) (J z)) :=
  ((d.add (d.add d)).s.s.s.add (spanD d w)).s.s

theorem samplesD (d : Num A I) (w : Num A J) :
    Num A (fun z => samples (I z) (J z)) :=
  let b := baseD d w
  let p := b.add b.s
  (p.add p).s.s

def listAt (H : N M → Real M → N M → Fn M) (d w : N M) :=
  minim (Ready H d w (cutoff d w) (pow (samples d w)))

theorem listD (a : GridDef H) : Step (listAt H) := by
  intro Γ A I J d w
  exact minD (P:=fun z => Ready H (I z) (J z) (cutoff (I z) (J z))
    (pow (samples (I z) (J z))))
    (readyD a d.up w.up (baseD d w).s.up (powerD (samplesD d w)).up (Num.norm (V.last A)))

theorem list_spec (a : Majorant H) (d w : N M) :
    Ready H d w (cutoff d w) (pow (samples d w)) (listAt H d w) :=
  (min_spec (P:=Ready H d w (cutoff d w) (pow (samples d w)))
    (fun l => readyD a.internal (Num.const _) (Num.const _) (Num.const _) (Num.const _) l)
    (ready a _ _ _ _)).1

def issue (H : N M → Real M → N M → Fn M) (d w : N M) :=
  cp (samples d w) (encodeTable (samples d w) (listAt H d w))

theorem issueD (a : GridDef H) : Step (issue H) :=
  fun d w => (samplesD d w).cp (encodeD (samplesD d w) (listD a d w))

def strong (H : N M → Real M → N M → Fn M) := schedule (issue H)
def historyAt (H : N M → Real M → N M → Fn M) := history (clockRow (issue H))
def atDepth (H : N M → Real M → N M → Fn M) (d : N M) := listAt H d (historyAt H d)

theorem strong_clock (a : GridDef H) : Clock (strong H) := by
  apply schedule_clock (issueD a)
  intro d w
  rw [issue,lo_cp]
  exact llt (zle _) (next _)

theorem strong_width (H : N M → Real M → N M → Fn M) (d : N M) :
    width (strong H) d = samples d (historyAt H d) := by
  rw [strong,width_eq,issue,lo_cp]
  rfl

theorem strong_table (H : N M → Real M → N M → Fn M) (d : N M) :
    table (strong H) d = encodeTable (width (strong H) d) (atDepth H d) := by
  rw [strong_width,strong,table_eq,issue,hi_cp]
  rfl

theorem sampled_entry (H : N M → Real M → N M → Fn M) (d : N M) (t : Real M)
    (l : i < pow (width (strong H) d)) :
    draw (strong H) (extTape t (pos (strong H) d) (width (strong H) d) i) d =
      look (atDepth H d) i := by
  rw [draw,ext_read t _ l,strong_table,table_read _ l]

theorem strong_uniform (a : Majorant H) (d : N M) (t : Real M) :
    OneOne (fun i => draw (strong H)
      (extTape t (pos (strong H) d) (width (strong H) d) i) d)
      (pow (width (strong H) d)) := by
  intro i j u v e
  dsimp only at e
  rw [sampled_entry H d t u,sampled_entry H d t v] at e
  rw [strong_width] at u v
  exact (list_spec a d (historyAt H d)).1 _ _ u v e

end MartinLR.Recovery.Signed
