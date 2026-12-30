import FirstJump.Coding.Internal.Vertex
import YuTail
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

open IU8114
theorem powerD (i : Num A I) : Num A (fun a => pow (I a)) := stretchD (Num.const 1) i
theorem look_in (w : N M) : Inside (look w) :=
  graph_exists ((Num.const w).look (Num.norm (V.root M)))

def words (j : N M) := minim (fun b => Lists (Level j) (pow j) (look b))

theorem listsD (j : Num A J) (w : Num A I) :
    D A (fun a => Lists (Level (J a)) (pow (J a)) (look (I a))) := by
  have b := powerD j
  unfold Lists OneOne
  apply D.and
  · apply D.allN; apply D.allN
    let i := (Num.norm (V.last A)).up
    let k := Num.norm (V.last A.up)
    exact (i.lt b.up.up).imp ((k.lt b.up.up).imp
      (((w.up.up.look i).eq (w.up.up.look k)).imp (i.eq k)))
  apply D.allN
  let x := Num.norm (V.last A)
  apply D.iff (levelD j.up x); apply D.exN
  let i := Num.norm (V.last A.up)
  exact (i.lt b.up.up).and ((w.up.up.look i).eq x.up)

theorem wordsD (j : Num A J) : Num A (fun a => words (J a)) :=
  minD (P:=fun a b => Lists (Level (J a)) (pow (J a)) (look b))
    (listsD j.up (Num.norm (V.last _)))

theorem words_spec (j : N M) : Lists (Level j) (pow j) (look (words j)) := by
  apply (min_spec (P:=fun b => Lists (Level j) (pow j) (look b))
    (fun h => listsD (Num.const _) h) ?_).1
  obtain ⟨u,g⟩ := level_count j
  refine ⟨tab (pow j) (val M u),?_,fun w => ?_⟩
  · intro i k a b e
    rw [look_tab (fnVal M u) a,look_tab (fnVal M u) b] at e
    exact g.1 _ _ a b e
  rw [g.2]
  exact ⟨fun ⟨i,a,e⟩ => ⟨i,a,(look_tab (fnVal M u) a).trans e⟩,
    fun ⟨i,a,e⟩ => ⟨i,a,(look_tab (fnVal M u) a).symm.trans e⟩⟩

def word (j i : N M) := look (words j) i
def slot (j w : N M) := IU821FO.index (word j) (pow j) w

theorem slotD (j : Num A J) (w : Num A I) : Num A (fun a => slot (J a) (I a)) :=
  let i := Num.norm (V.last A)
  Num.pick (r:=fun a n => n < pow (J a) ∧ word (J a) n = I a)
    ((i.lt (powerD j).up).and (((wordsD j).up.look i).eq w.up))

theorem slot_spec (h : Level j i) : slot j i < pow j ∧ word j (slot j i) = i :=
  (words_spec j).recovers h

theorem slot_word (h : i < pow j) : slot j (word j i) = i := by
  have e := slot_spec ((words_spec j).has h)
  exact (words_spec j).1 _ _ e.1 h e.2

def branch (a b : Real M) (p : N M) :=
  tape (fun i => if i < p then bit a i else bit b (cut i p))

theorem branchD (a : RV A X) (b : RV A Y) (p : Num A I) :
    RV A (fun z => branch (X z) (Y z) (I z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (t:=fun z i => if i < I z then bit (X z) i else bit (Y z) (cut i (I z)))
    (Num.cond (i.lt p.up) (bitD a.up i) (bitD b.up (i.cut p.up)))

theorem branch_bit (a b : Real M) (p i : N M) :
    bit (branch a b p) i = if i < p then bit a i else bit b (cut i p) := by
  let u := Num.norm (V.root M)
  have h : Inside (fun i => if i < p then bit a i else bit b (cut i p)) :=
    graph_exists (Num.cond (u.lt (Num.const _)) (bitD (RV.const _) u)
      (bitD (RV.const _) (u.cut (Num.const _))))
  rw [branch,h.bit_tape]
  split <;> rw [bit_bool]

theorem branch_pre (a b : Real M) (p : N M) : Agree a (branch a b p) p :=
  fun i e => by rw [branch_bit,ite_eq_left e]

theorem branch_post (a b : Real M) (p : N M) : Exit.tail (branch a b p) p = b := by
  apply Real.by_bit
  intro i
  rw [Exit.tail_bit,branch_bit,ite_eq_right (nlt (leP _ _)),Exit.cut_plus]

def extTape (t : Real M) (p j i : N M) := branch t (sample (word j i)) p
def extWord (t : Real M) (p j i : N M) := Cyl (extTape t p j i) (plus p j)

theorem extD (a : RV A X) (p : Num A I) (j : Num A J) (i : Num A K) :
    RV A (fun z => extTape (X z) (I z) (J z) (K z)) :=
  branchD a (sampleD ((wordsD j).look i)) p

theorem ext_pre (t : Real M) (p j i : N M) : Agree t (extTape t p j i) p := branch_pre _ _ _

theorem ext_read (t : Real M) (p : N M) (h : i < pow j) :
    readWord (extTape t p j i) p j = word j i := by
  rw [word_eq,extTape,branch_post]
  exact ((level_iff _ _).mp ((words_spec j).has h)).symm

theorem prefix_eq (a : Agree r t i) (b : readWord r i j = readWord t i j) :
    Agree r t (plus i j) := by
  rw [word_eq,word_eq] at b
  have g : Agree (Exit.tail r i) (Exit.tail t i) j :=
    agreeCyl (by rw [b]; exact own _ _)
  intro k hk
  rcases split_lt k i with u|u
  · exact a k u
  obtain ⟨l,rfl⟩ := apart u
  have v : l < j := (split_lt l j).resolve_right (fun e => nlt (monoR i e) hk)
  have w := g _ v
  rwa [Exit.tail_bit,Exit.tail_bit] at w

def Extends (t : Real M) (p j w : N M) :=
  ∃ r, w = Cyl r (plus p j) ∧ Agree t r p

/-- Each cylinder in a fixed atom of the past appears exactly once. -/
theorem uniform (t : Real M) (p j : N M) :
    Lists (Extends t p j) (pow j) (extWord t p j) := by
  constructor
  · intro i k a b e
    have h : Agree (extTape t p j i) (extTape t p j k) (plus p j) := by
      apply agreeCyl
      unfold extWord at e
      rw [e]; exact own _ _
    have c := word_agree h
    rw [ext_read t p a,ext_read t p b] at c
    exact (words_spec j).1 _ _ a b c
  intro w
  constructor
  · rintro ⟨r,rfl,h⟩
    have l : Level j (readWord r p j) := ⟨_,word_eq _ _ _⟩
    obtain ⟨i,hi,e⟩ := ((words_spec j).2 _).mp l
    refine ⟨i,hi,cyl_eq (prefix_eq ?_ ((ext_read t p hi).trans e))⟩
    exact fun k g => (ext_pre t p j i k g).symm.trans (h k g)
  rintro ⟨i,_,rfl⟩
  exact ⟨_,rfl,ext_pre _ _ _ _⟩

theorem ext_card (t : Real M) (p j : N M) : Card (Extends t p j) (pow j) :=
  (uniform t p j).card (graph_exists (cylD
    (extD (RV.const t) (Num.const p) (Num.const j) (Num.norm (V.root M))) (Num.const _)))

end FirstJump.Coding.Internal
