import FirstJump.Coding.Internal.Degree
import YuCuts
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

structure Clock (s : Fn M) : Prop where
  inside : Inside s
  start : pos s 0 = 1
  fresh : ∀ d, 0 < width s d
  advance : ∀ d, pos s (S d) = plus (pos s d) (width s d)
  high : ∀ d, d < pos s d
  past : ∀ d i, i < d → plus (pos s i) (width s i) ≤ pos s d

theorem lo_bound (t : N M) : lo t ≤ t := by
  have e := (pick_iff (0 : N M) (fun a => ∃ b, cp a b = t) (lo t)).mp rfl
  rcases e with ⟨⟨b,l⟩,_⟩|⟨p,_⟩
  · exact ll (cpL _ b) (.inl l)
  rw [p]; exact zle _

theorem hi_bound (t : N M) : hi t ≤ t := by
  have e := (pick_iff (0 : N M) (fun b => ∃ a, cp a b = t) (hi t)).mp rfl
  rcases e with ⟨⟨b,l⟩,_⟩|⟨p,_⟩
  · exact ll (cpR b _) (.inl l)
  rw [p]; exact zle _

theorem joinAgree (a : Agree x y n) (b : Agree r t n) : Agree (join x r) (join y t) n := by
  intro i h
  rcases parity i with ⟨j,rfl|rfl⟩
  · rw [ev,(join_spec x r j).1,(join_spec y t j).1,a j (llt (leP _ _) h)]
  rw [ev,(join_spec x r j).2,(join_spec y t j).2,b j (llt (leP _ _) (trans (next _) h))]

theorem splitAgree (h : Agree x y (ev n)) : Agree (leftTape x) (leftTape y) n ∧
    Agree (rightTape x) (rightTape y) n := by
  constructor <;> intro i hi
  · rw [left_bit,left_bit,h _ (trans (next _) (evlt hi))]
  rw [right_bit,right_bit,h _ (evlt hi)]

theorem word_eq (t : Real M) (p j : N M) :
    readWord t p j = Cyl (Exit.tail t p) j := by
  unfold readWord Cyl
  congr 1
  funext i
  exact (Exit.tail_bit _ _ _).symm

theorem word_agree (h : Agree r t (plus i j)) : readWord r i j = readWord t i j := by
  rw [word_eq,word_eq]
  exact cyl_eq (Exit.tail_agree h)

theorem agree_limit (s : Fn M) (x R : Real M) (h : k ≤ d) : Agree (vd s d x R) (v s x R) k :=
  fun i hi => (vd_bit _ _ _ _ _).trans (ite_eq_left (llt (lo_bound i) (tll hi h)))

theorem stage_eq (a : Clock s) {T : Real M} (c : Agree (stream x R) (stream y T) d)
    (b : Agree (rightTape R) (rightTape T) (pos s d)) : vd s d x R = vd s d y T := by
  apply Real.by_bit
  intro i
  rw [vd_bit,vd_bit]
  by_cases h : lo i < d
  · have e : mark s x R (lo i) = mark s y T (lo i) := by
      unfold mark draw
      rw [c _ h,word_agree (b.mono (a.past _ _ h))]
    rw [ite_eq_left h,ite_eq_left h,v,v,code_bit (mark_in a.inside _ _),
        code_bit (mark_in a.inside _ _),e]
  rw [ite_eq_right h,ite_eq_right h]

theorem stage_local (a : Clock s) {T : Real M} (h : Agree x y (ev (pos s d)))
    (g : Agree R T (ev (pos s d))) : vd s d x R = vd s d y T := by
  have l := splitAgree g
  have w : Agree x y (pos s d) := h.mono (leP _ _)
  exact stage_eq a ((joinAgree (joinAgree w l.1) l.2).mono (.inr (a.high _))) l.2

theorem limit_local (a : Clock s) {T : Real M} (h : Agree x y (ev (pos s d)))
    (g : Agree R T (ev (pos s d))) : Agree (v s x R) (v s y T) d := by
  have u := agree_limit s x R (refl d)
  rw [stage_local a h g] at u
  exact fun i hi => (u i hi).symm.trans (agree_limit s y T (refl d) i hi)

theorem settled (a : Clock s) (x r : Real M) {u : Real M} (h : Agree t u (pos s d)) :
    vd s d x (join r t) = vd s d x (join r u) ∧
    bit (stream x (join r t)) d = bit (stream x (join r u)) d := by
  have c : Agree (stream x (join r t)) (stream x (join r u)) (pos s d) := by
    simp only [stream,left_join,right_join]
    exact joinAgree (fun _ _ => rfl) h
  refine ⟨stage_eq a (c.mono (.inr (a.high d))) ?_,c _ (a.high d)⟩
  simpa only [right_join] using h

def childFn (y : Real M) (d e l i : N M) :=
  if lo i = d ∧ cp l e = hi i then 1 else bit y i

def child (y : Real M) (d e l : N M) := tape (childFn y d e l)

theorem childD (a : RV A X) (d : Num A I) (e : Num A J) (l : Num A K) :
    RV A (fun z => child (X z) (I z) (J z) (K z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (t:=fun z => childFn (X z) (I z) (J z) (K z))
    (Num.cond ((i.lo.eq d.up).and ((l.up.cp e.up).eq i.hi)) (Num.const _) (bitD a.up i))

theorem child_bit (y : Real M) (d e l i : N M) :
    bit (child y d e l) i = childFn y d e l i := by
  let n := Num.norm (V.root M)
  have u : Inside (childFn y d e l) := graph_exists (Num.cond ((n.lo.eq (Num.const _)).and ((Num.const _).eq n.hi)) (Num.const _) (bitD (RV.const _) n))
  rw [child,u.bit_tape,childFn]
  split
  · rw [b1]
  rw [bit_bool]

theorem child_near (y : Real M) (d e : N M) (h : k ≤ l) :
    Agree (child y d e l) y k := by
  intro i g
  rw [child_bit,childFn]
  exact ite_eq_right fun e => ne_of_lt (llt (hi_bound i) (tll g (ll h (cpL l _)))) e.2.symm

theorem vd_next (h : Inside s) (d : N M) (x R : Real M) :
    vd s (S d) x R = child (vd s d x R) d (bit (stream x R) d) (draw s (rightTape R) d) := by
  apply Real.by_bit
  intro i
  rw [vd_bit,child_bit,childFn,vd_bit]
  by_cases e : lo i = d
  · rw [e,ite_eq_left (next _),v,code_bit (mark_in h _ _),ite_eq_right (ir d)]
    simp only [mark,e,true_and]
  simp only [e,false_and,ite_false]
  rcases split_lt (lo i) d with u|u
  · rw [ite_eq_left u,ite_eq_left (ltS.mpr (.inr u))]
  have a : ¬ lo i < S d := fun g => e (anti (ltS.mp g) u)
  rw [ite_eq_right a,ite_eq_right (nlt u)]

end FirstJump.Coding.Internal
