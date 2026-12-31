import MartinLR.Recovery.ExtraClock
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

/-- Actual signed variation of one state at one test level. The mass
unit of this numerator is 2^(2q + samples d w). -/
def delta (H : N M → Real M → N M → Fn M) (d w i q n : N M) :=
  variation H (parentAt d w i) d (bitAt d w i) n (samples d w) (listAt H d w) q

theorem deltaD {Q L : Γ → N M} (a : GridDef H) (d : Num A I) (w : Num A J)
    (i : Num A K) (q : Num A Q) (n : Num A L) :
    Num A (fun z => delta H (I z) (J z) (K z) (Q z) (L z)) :=
  variationD a (parentD d w i) d (bitAtD d w i) n (samplesD d w) (listD a d w) q

theorem delta_in (a : GridDef H) (d w i q : N M) : Inside (delta H d w i q) :=
  graph_exists (deltaD a (Num.const d) (Num.const w) (Num.const i) (Num.const q)
    (Num.norm (V.root M)))

theorem early (a : Majorant H) (h : i < pow (spanBits d w)) (e : n < cutoff d w) :
    Later fun q => stretch (delta H d w i q n) (plus (baseBits d w) n) ≤
      stretch (mass q) (samples d w) := by
  apply Later.map ((list_spec a d w).2 i h n e)
  intro q r
  apply ll (scale_order _ (monoR (baseBits d w) (le_of_lt e)))
  exact power_l1 (rows_in a.internal (kids _ _ _ _) _ _ _)
    (rows_in (Z:=fun _ => parentAt d w i) a.internal (constSeq _) _ _ _) rfl r

theorem late (a : Majorant H) (d w i n : N M) :
    Later fun q => stretch (delta H d w i q (plus (cutoff d w) n)) (plus (baseBits d w) n) ≤
      stretch (mass q) (samples d w) := by
  apply high_level a (kids _ _ _ _) _ _
  rw [cutoff,sp]
  exact refl _

def levels (H : N M → Real M → N M → Fn M) (d w m q i : N M) :=
  accum (delta H d w i q) m

theorem levelsD {Q L : Γ → N M} (a : GridDef H) (d : Num A I) (w : Num A J)
    (m : Num A K) (q : Num A Q) (i : Num A L) :
    Num A (fun z => levels H (I z) (J z) (K z) (Q z) (L z)) :=
  sumD (F:=fun z => delta H (I z) (J z) (L z) (Q z)) m
    (deltaD a d.up w.up i.up q.up (Num.norm (V.last A)))

theorem levels_in (a : GridDef H) (d w m q : N M) : Inside (levels H d w m q) :=
  graph_exists (levelsD a (Num.const d) (Num.const w) (Num.const m) (Num.const q)
    (Num.norm (V.root M)))

theorem all_levels (a : Majorant H) (m : N M) (h : i < pow (spanBits d w)) :
    Later fun q => stretch (levels H d w m q i) (stateBits d w) ≤
      stretch (mass q) (samples d w) := by
  let G := fun n q => stretch (delta H d w i q n) (plus (baseBits d w) n) ≤
    stretch (mass q) (samples d w)
  let T := fun n q => stretch (delta H d w i q (plus (cutoff d w) n)) (plus (baseBits d w) n) ≤
    stretch (mass q) (samples d w)
  have g : Later (fun q => ∀ n, n < cutoff d w → G n q) := by
    apply finite_later (P:=G)
    · exact fun n q => (stretchD (deltaD a.internal (Num.const _) (Num.const _) (Num.const _)
        q n) ((Num.const _).add n)).le (stretchD (massD q) (Num.const _))
    exact fun _ e => early a h e
  have t : Later (fun q => ∀ n, n < m → T n q) := by
    apply finite_later (P:=T)
    · exact fun n q => (stretchD (deltaD a.internal (Num.const _) (Num.const _) (Num.const _)
        q ((Num.const _).add n)) ((Num.const _).add n)).le (stretchD (massD q) (Num.const _))
    exact fun _ _ => late a _ _ _ _
  exact (g.both t).map fun q l =>
    sum_pairs (delta_in a.internal _ _ _ _) (cutoff d w) l.1 l.2
end MartinLR.Recovery.Signed
