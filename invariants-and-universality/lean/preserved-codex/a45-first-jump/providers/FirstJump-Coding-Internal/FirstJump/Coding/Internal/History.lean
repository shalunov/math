import FirstJump.Coding.Internal.Words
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

/-- Numeric table of prior outputs of an arbitrary definable instruction. -/
def extendRow (d w a : N M) := tab (S d) (fun i => if i < d then look w i else a)
def history (g : N M → N M → N M) (d : N M) :=
  iter 0 (fun i w => extendRow i w (g i w)) d
def run (g : N M → N M → N M) (d : N M) := g d (history g d)

variable {g : N M → N M → N M}

theorem extendD (d : Num A I) (w : Num A J) (a : Num A K) :
    Num A (fun z => extendRow (I z) (J z) (K z)) :=
  let i := Num.norm (V.last A)
  d.s.tab (r:=fun z i => if i < I z then look (J z) i else K z)
    (Num.cond (i.lt d.up) (w.up.look i) a.up)

theorem extend_eq (w a : N M) (h : i < S d) :
    look (extendRow d w a) i = if i < d then look w i else a := by
  let k := Num.norm (V.root M)
  exact look_tab (a:=fun i => if i < d then look w i else a)
    (graph_exists (Num.cond (k.lt (Num.const _)) ((Num.const _).look k) (Num.const _))) h

theorem histStep (h : Step g) : Step (fun i w => extendRow i w (g i w)) :=
  fun i w => extendD i w (h i w)

theorem histD (h : Step g) (d : Num A I) : Num A (fun z => history g (I z)) :=
  Num.iter (s:=fun _ i w => extendRow i w (g i w)) (Num.const 0) d
    (histStep h (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem hist_succ (h : Step g) (d : N M) :
    history g (S d) = extendRow d (history g d) (run g d) := iter_succ 0 (histStep h) d

theorem run_in (h : Step g) : Inside (run g) :=
  let i := Num.norm (V.root M)
  graph_exists (h i (histD h i))

theorem hist_look (h : Step g) (d : N M) : ∀ i, i < d → look (history g d) i = run g i := by
  apply D.ind (r:=fun d => ∀ i, i < d → look (history g d) i = run g i) _ _ _ d
  · apply D.allN
    let n := Num.norm (V.root M)
    let i := Num.norm (V.last (base M))
    exact (i.lt n.up).imp (((histD h n).up.look i).eq ((FnV.fixed (run_in h)).call i))
  · exact fun i e => (lt0 i e).elim
  intro d ih i hi
  rw [hist_succ h,extend_eq _ _ hi]
  rcases ltS.mp hi with rfl|u
  · rw [ite_eq_right (ir _)]
  rw [ite_eq_left u,ih i u]

def cursor (d w : N M) :=
  if d = 0 then 1 else plus (lo (look w (pred d))) (lo (hi (look w (pred d))))

theorem cursorD (d : Num A I) (w : Num A J) : Num A (fun z => cursor (I z) (J z)) :=
  let a := w.look d.pred
  Num.cond (d.eq (Num.const _)) (Num.const _) (a.lo.add a.hi.lo)

theorem makeClock (hs : Inside s) (start : pos s 0 = 1)
    (fresh : ∀ d, 0 < width s d)
    (adv : ∀ d, pos s (S d) = plus (pos s d) (width s d)) : Clock s := by
  have a (i : N M) : pos s i < pos s (S i) := by
    rw [adv]
    have e := strictR (pos s i) (fresh i)
    rwa [p0] at e
  refine ⟨hs,start,fresh,adv,fun d => ?_,fun d => ?_⟩
  · apply D.ind (r:=fun d => d < pos s d) _ _ _ d
    · let k := Num.norm (V.root M)
      exact k.lt ((FnV.fixed hs).call k).lo
    · rw [start]; exact next 0
    intro i ih
    exact llt (Sle.mpr ih) (a i)
  apply D.ind (r:=fun d => ∀ i, i < d → plus (pos s i) (width s i) ≤ pos s d) _ _ _ d
  · apply D.allN
    let n := Num.norm (V.root M)
    let i := Num.norm (V.last (base M))
    let r := (FnV.fixed hs).call i
    exact (i.lt n.up).imp ((r.lo.add r.hi.lo).le ((FnV.fixed hs).call n.up).lo)
  · exact fun i e => (lt0 i e).elim
  intro k ih i hi
  rcases ltS.mp hi with rfl|u
  · exact .inl (adv i).symm
  exact ll (ih i u) (.inr (a _))

/-- The instruction chooses a width and a finite lookup table. The cursor
is computed from the history, so it is independent of all inputs. -/
def clockRow (g : N M → N M → N M) (d w : N M) := cp (cursor d w) (g d w)
def schedule (g : N M → N M → N M) := run (clockRow g)

theorem clockStep (h : Step g) : Step (clockRow g) := fun d w => (cursorD d w).cp (h d w)

theorem pos_eq (g : N M → N M → N M) (d : N M) :
    pos (schedule g) d = cursor d (history (clockRow g) d) := lo_cp _ _

theorem width_eq (g : N M → N M → N M) (d : N M) :
    width (schedule g) d = lo (g d (history (clockRow g) d)) := by
  unfold width schedule run clockRow
  rw [hi_cp]

theorem table_eq (g : N M → N M → N M) (d : N M) :
    table (schedule g) d = hi (g d (history (clockRow g) d)) := by
  unfold table schedule run clockRow
  rw [hi_cp]

theorem schedule_clock (h : Step g) (positive : ∀ d w, 0 < lo (g d w)) : Clock (schedule g) := by
  refine makeClock (run_in (clockStep h)) ?_ ?_ ?_
  · rw [pos_eq,cursor,ite_eq_left rfl]
  · intro d
    rw [width_eq]
    exact positive _ _
  intro d
  rw [pos_eq,cursor,ite_eq_right (sn d),pred_s,hist_look (clockStep h) _ d (next _)]
  rfl

theorem stage_history (h : Step g) (d : N M) (x R : Real M) :
    vd (look (history g d)) d x R = vd (run g) d x R := by
  apply Real.by_bit
  intro i
  rw [vd_bit,vd_bit]
  by_cases hi : lo i < d
  · rw [ite_eq_left hi,ite_eq_left hi,v,v,code_bit (mark_in (look_in _) _ _),
        code_bit (mark_in (run_in h) _ _)]
    unfold mark draw table width pos
    rw [hist_look h d _ hi]
  rw [ite_eq_right hi,ite_eq_right hi]

end FirstJump.Coding.Internal
