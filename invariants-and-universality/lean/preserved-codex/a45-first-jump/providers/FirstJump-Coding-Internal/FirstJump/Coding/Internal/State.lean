import FirstJump.Coding.Internal.History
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

def wordCap (j : N M) := minim (fun b => ∀ i, Level j i → i < b)

theorem capSpecD (j : Num A J) (b : Num A I) :
    D A (fun a => ∀ i, Level (J a) i → i < I a) :=
  D.allN (r:=fun a i => Level (J a) i → i < I a)
    ((levelD j.up (Num.norm (V.last A))).imp ((Num.norm (V.last A)).lt b.up))

theorem capD (j : Num A J) : Num A (fun z => wordCap (J z)) :=
  minD (P:=fun z b => ∀ i, Level (J z) i → i < b) (capSpecD j.up (Num.norm (V.last A)))

theorem cap_spec (j : N M) : ∀ i, Level j i → i < wordCap j :=
  (min_spec (P:=fun b => ∀ i, Level j i → i < b)
    (fun h => capSpecD (Num.const _) h) (level_count j).bounded).1

def encodeTable (j l : N M) := tab (wordCap j) (fun i => look l (slot j i))

theorem encodeD (j : Num A J) (l : Num A K) :
    Num A (fun z => encodeTable (J z) (K z)) :=
  (capD j).tab (r:=fun z i => look (K z) (slot (J z) i))
    (l.up.look (slotD j.up (Num.norm (V.last A))))

theorem table_read (l : N M) (h : i < pow j) :
    look (encodeTable j l) (word j i) = look l i := by
  have u : Inside (fun w => look l (slot j w)) :=
    graph_exists ((Num.const l).look (slotD (Num.const j) (Num.norm (V.root M))))
  rw [encodeTable,look_tab u (cap_spec j (word j i) ((words_spec j).has h)),slot_word h]

def stateX (w : N M) := leftTape (leftTape (sample w))
def stateR (w : N M) := join (rightTape (leftTape (sample w))) (rightTape (sample w))
def stateBit (d w : N M) := bit (sample w) d
def stateParent (s : Fn M) (d w : N M) := vd s d (stateX w) (stateR w)
def stateWord (s : Fn M) (d : N M) (x R : Real M) := Cyl (stream x R) (ev (pos s d))

theorem stateD (u : FnV A F) (d : Num A I) (w : Num A J) :
    RV A (fun z => stateParent (F z) (I z) (J z)) :=
  vdD u d (leftD (leftD (sampleD w))) ((rightD (leftD (sampleD w))).join (rightD (sampleD w)))

theorem state_stream (w : N M) : stream (stateX w) (stateR w) = sample w := by
  rw [stateX,stateR,stream,left_join,right_join,rejoin,rejoin]

theorem state_rep (a : Clock s) (d : N M) (x R : Real M) :
    stateWord s d x R < wordCap (ev (pos s d)) ∧
    stateParent s d (stateWord s d x R) = vd s d x R ∧
    stateBit d (stateWord s d x R) = bit (stream x R) d := by
  let w := stateWord s d x R
  have e : Agree (sample w) (stream x R) (ev (pos s d)) :=
    fun i h => (agreeCyl (a:=stream x R) (n:=ev (pos s d)) (sample_mem _) i h).symm
  have u : Agree (stream (stateX w) (stateR w)) (stream x R) (ev (pos s d)) := by
    rw [state_stream]; exact e
  have l : d < ev (pos s d) := tll (a.high d) (leP _ _)
  refine ⟨cap_spec _ _ ⟨_,rfl⟩,stage_eq a (u.mono (.inr l)) ?_,e d l⟩
  have b := (splitAgree u).2
  simp only [stream,right_join] at b
  exact b

theorem finite_range (a : Clock s) (d : N M) :
    ∃ b : N M, ∃ p : N M → Real M,
      (∀ {Γ : Type u} {A : Ctx M Γ} {I}, Num A I → RV A (fun z => p (I z))) ∧
      ∀ x R, ∃ i, i < b ∧ p i = vd s d x R := by
  exact ⟨wordCap (ev (pos s d)),stateParent s d,fun w =>
    stateD (FnV.fixed a.inside) (Num.const d) w,fun x R =>
    ⟨_,(state_rep a d x R).1,(state_rep a d x R).2.1⟩⟩

theorem sampled_vertex (a : Clock s) (x r t : Real M) (d : N M) (l : N M)
    (u : table s d = encodeTable (width s d) l) (h : i < pow (width s d)) :
    vd s (S d) x (join r (extTape t (pos s d) (width s d) i)) =
    child (vd s d x (join r t)) d (bit (stream x (join r t)) d) (look l i) := by
  have g := settled a x r (ext_pre t (pos s d) (width s d) i)
  rw [vd_next a.inside,← g.1,← g.2,right_join,draw,ext_read t _ h,u,table_read _ h]

end FirstJump.Coding.Internal
