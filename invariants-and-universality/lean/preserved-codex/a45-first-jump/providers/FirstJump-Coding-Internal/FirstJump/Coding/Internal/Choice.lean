import FirstJump.Coding.Internal.Node
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

def spanBits (d w : N M) := ev (cursor d w)
def rate (d w : N M) := plus d (spanBits d w)
def exponent (k : N M) := S (S (ev k))
def bits (d w : N M) := exponent (rate d w)
def atom (d w i : N M) := word (spanBits d w) i
def parentAt (d w i : N M) := stateParent (look w) d (atom d w i)
def bitAt (d w i : N M) := stateBit d (atom d w i)

def Suitable (H : N M → Real M → N M → Fn M) (d w m l : N M) :=
  OneOne (look l) m ∧ ∀ i, i < pow (spanBits d w) → ∀ n, n < S (rate d w) →
    GoodNode H (parentAt d w i) d (bitAt d w i) n m l

theorem spanD (d : Num A I) (w : Num A J) :
    Num A (fun z => spanBits (I z) (J z)) := (cursorD d w).add (cursorD d w)

theorem rateD (d : Num A I) (w : Num A J) :
    Num A (fun z => rate (I z) (J z)) := d.add (spanD d w)

theorem bitsD (d : Num A I) (w : Num A J) :
    Num A (fun z => bits (I z) (J z)) := ((rateD d w).add (rateD d w)).s.s

theorem atomD (d : Num A I) (w : Num A J) (i : Num A K) :
    Num A (fun z => atom (I z) (J z) (K z)) := (wordsD (spanD d w)).look i

theorem parentD (d : Num A I) (w : Num A J) (i : Num A K) :
    RV A (fun z => parentAt (I z) (J z) (K z)) :=
  stateD (F:=fun z => look (J z)) (w.up.look (Num.norm (V.last A))) d (atomD d w i)

theorem bitAtD (d : Num A I) (w : Num A J) (i : Num A K) :
    Num A (fun z => bitAt (I z) (J z) (K z)) := bitD (sampleD (atomD d w i)) d

theorem oneD (l : Num A I) (m : Num A J) :
    D A (fun z => OneOne (look (I z)) (J z)) := by
  apply D.allN; apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (i.lt m.up.up).imp ((j.lt m.up.up).imp
    (((l.up.up.look i).eq (l.up.up.look j)).imp (i.eq j)))

theorem suitableD {L : Γ → N M} (a : GridDef H) (d : Num A I) (w : Num A J)
    (m : Num A K) (l : Num A L) : D A (fun z => Suitable H (I z) (J z) (K z) (L z)) := by
  apply D.and (oneD l m)
  apply D.allN
  let i := Num.norm (V.last A)
  apply D.imp (i.lt (powerD (spanD d w)).up)
  apply D.allN
  let n := Num.norm (V.last A.up)
  exact (n.lt (rateD d w).s.up.up).imp (nodeD a (parentD d.up w.up i).up d.up.up
    (bitAtD d.up w.up i).up n m.up.up l.up.up)

theorem fit_all (a : Majorant H) (d w m l : N M) :
    Later fun b => ∀ i, i < pow (spanBits d w) → ∀ n, n < S (rate d w) →
      Fits H (parentAt d w i) d (bitAt d w i) n m l b := by
  apply finite_later (P:=fun i b => ∀ n, n < S (rate d w) →
    Fits H (parentAt d w i) d (bitAt d w i) n m l b)
  · intro Γ A I J i b
    apply D.allN
    let n := Num.norm (V.last A)
    let y := parentD (Num.const d) (Num.const w) i
    let e := bitAtD (Num.const d) (Num.const w) i
    exact (n.lt (Num.const _)).imp (fitsD a.internal y.up (Num.const _) e.up n
      (Num.const _) (Num.const _) b.up)
  intro i _
  apply finite_later (P:=fun n b => Fits H (parentAt d w i) d (bitAt d w i) n m l b)
  · exact fun n b => fitsD a.internal (RV.const _) (Num.const _) (Num.const _) n
      (Num.const _) (Num.const _) b
  intro n _
  exact weak_cross a (kids _ _ _ _) _ _ _ _ _

theorem choose_list (a : Majorant H) (d w m : N M) : ∃ l, Suitable H d w m l := by
  apply D.ind (r:=fun k => ∃ l, Suitable H d w k l) _ _ _ m
  · apply D.exN
    exact suitableD a.internal (Num.const d) (Num.const w) (Num.norm (V.root M)).up
      (Num.norm (V.last (base M)))
  · exact ⟨0,fun i _ h => (lt0 i h).elim,fun _ _ _ _ => node_start a.internal _ _ _ _ _⟩
  rintro m ⟨l,v,t⟩
  obtain ⟨c,g⟩ := fit_all a d w m l
  obtain ⟨k,h⟩ := finite_bound (look_in l) m
  let b := plus c (S k)
  have u : ∀ i, i < m → look l i < b :=
    fun i e => tll (ltS.mpr (h i e)) (leQ _ _)
  exact ⟨extendRow m l b,inj_extend v u,fun i hi n hn =>
    node_succ a (t i hi n hn) (g b (leP _ _) i hi n hn)⟩

def chosen (H : N M → Real M → N M → Fn M) (d w : N M) :=
  minim (Suitable H d w (pow (bits d w)))

theorem chosenD (a : GridDef H) : Step (chosen H) :=
  by
    intro Γ A I J d w
    exact minD (P:=fun z => Suitable H (I z) (J z) (pow (bits (I z) (J z))))
      (suitableD a d.up w.up (powerD (bitsD d w)).up (Num.norm (V.last A)))

theorem chosen_spec (a : Majorant H) (d w : N M) :
    Suitable H d w (pow (bits d w)) (chosen H d w) :=
  (min_spec (P:=Suitable H d w (pow (bits d w)))
    (fun l => suitableD a.internal (Num.const _) (Num.const _) (Num.const _) l)
    (choose_list a _ _ _)).1

def instruction (H : N M → Real M → N M → Fn M) (d w : N M) :=
  cp (bits d w) (encodeTable (bits d w) (chosen H d w))

theorem instructionD (a : GridDef H) : Step (instruction H) :=
  fun d w => (bitsD d w).cp (encodeD (bitsD d w) (chosenD a d w))

def plan (H : N M → Real M → N M → Fn M) := schedule (instruction H)
def pastRows (H : N M → Real M → N M → Fn M) := history (clockRow (instruction H))
def markers (H : N M → Real M → N M → Fn M) (d : N M) := chosen H d (pastRows H d)

theorem clock (a : GridDef H) : Clock (plan H) := by
  apply schedule_clock (instructionD a)
  intro d w
  rw [instruction,lo_cp]
  exact llt (zle _) (next _)

theorem width_plan (H : N M → Real M → N M → Fn M) (d : N M) :
    width (plan H) d = bits d (pastRows H d) := by
  rw [plan,width_eq,instruction,lo_cp]
  rfl

theorem table_plan (H : N M → Real M → N M → Fn M) (d : N M) :
    table (plan H) d = encodeTable (width (plan H) d) (markers H d) := by
  rw [width_plan,plan,table_eq,instruction,hi_cp]
  rfl

end FirstJump.Coding.Internal
