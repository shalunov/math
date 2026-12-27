import IU861NativePrinted

/-!
The positive-rational cut representation stores Cantor codes and omits
numerator zero. The lifted cut stores ordered pairs and tests zero against
exactly the same strict upper witnesses as any other numerator.
-/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus


def PairTest (M : Model.{u}) (A p : M.obj) :=
  0 < asN M (Second M p) ∧
    ∃ r, M.mem r A ∧
      asN M (First M p) *ₘ (qRead M r).den < (qRead M r).num *ₘ asN M (Second M p)

def liftCut (M : Model.{u}) (A : M.obj) :=
  collect M fun p => M.mem p (ProdObj M M.omega M.omega) ∧ PairTest M A p

variable {Γ : Type u} {C : Ctx M Γ}

theorem dPairTest {A p : Γ → M.obj} (dA : V C A) (dp : V C p) :
    D C (fun t => PairTest M (A t) (p t)) := by
  have x := Num.norm (vFirst dp)
  have y := Num.norm (vSecond dp)
  apply D.and ((Num.const 0).lt y)
  apply D.ex
  exact ((V.last C).mem dA.up).and
    ((numTimes x.up (numQReadDen (V.last C))).lt (numTimes (numQReadNum (V.last C)) y.up))

theorem liftCut_spec (A p : M.obj) :
    M.mem p (liftCut M A) ↔ M.mem p (ProdObj M M.omega M.omega) ∧ PairTest M A p :=
  collect_spec _ (sep _ (dPairTest (V.const A) (V.root M))) _

theorem vLiftCut {A : Γ → M.obj} (dA : V C A) :
    V C (fun t => liftCut M (A t)) := by
  apply V.spec (r:=fun t X => ∀ p, M.mem p X ↔
    M.mem p (ProdObj M M.omega M.omega) ∧ PairTest M (A t) p)
  · apply D.all
    let p := V.last C.up
    exact (p.mem (V.last C).up).iff ((p.mem (V.const _)).and (dPairTest dA.up.up p))
  · exact fun t X => ⟨fun h => M.ext _ _ fun p => (h p).trans (liftCut_spec _ p).symm,
      by rintro rfl; exact liftCut_spec _⟩

theorem liftCut_bound (A : M.obj) :
    M.mem (liftCut M A) (M.power (ProdObj M M.omega M.omega)) :=
  (M.power_spec _ _).mpr fun p h => ((liftCut_spec A p).mp h).1

theorem liftCut_empty (M : Model.{u}) : liftCut M M.empty = M.empty := by
  apply M.ext
  intro p
  constructor
  · intro h
    obtain ⟨r,hr,_⟩ := ((liftCut_spec _ _).mp h).2.2
    exact (M.empty_spec _ hr).elim
  · exact fun h => (M.empty_spec _ h).elim

def marked (A : M.obj) (x y : N M) := M.mem (M.ordered x.v y.v) (liftCut M A)

theorem marked_iff {A : M.obj} (a : M.mem A (NumberCuts M)) (x y : N M) :
    marked A x y ↔ 0 < y ∧ ∃ q : QPos M, cutHas A q ∧ x *ₘ q.den < q.num *ₘ y := by
  unfold marked
  rw [liftCut_spec, and_iff_right (pair_mem x.ok y.ok)]
  simp only [PairTest, first_ord, second_ord, asN_v]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,hr,h⟩
    have e := qCode_read (((numerical_cut_spec A).mp a).1 r hr)
    exact ⟨qRead M r,by rwa [cutHas,e],h⟩
  · rintro ⟨q,hq,h⟩
    exact ⟨qCode q,hq,by simpa only [qRead_code] using h⟩

theorem marked_pos {A : M.obj} (a : M.mem A (NumberCuts M)) (q : QPos M) :
    marked A q.num q.den ↔ cutHas A q := by
  rw [marked_iff a,and_iff_right q.den_pos]
  constructor
  · rintro ⟨_,hr,h⟩
    exact numerical_cut_down a hr h
  · exact numerical_cut_round a

theorem liftCut_zero_iff {A : M.obj} (a : M.mem A (NumberCuts M)) :
    liftCut M A = M.empty ↔ A = M.empty := by
  constructor
  · intro h
    apply numerical_cut_ext a (numerical_zero M)
    intro q
    rw [← marked_pos a,marked,h]
    exact iff_of_false (M.empty_spec _) (M.empty_spec _)
  · rintro rfl
    exact liftCut_empty M

theorem liftCut_inj {A B : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (e : liftCut M A = liftCut M B) : A = B := by
  apply numerical_cut_ext a b
  intro q
  rw [← marked_pos a,← marked_pos b,marked,marked,e]

theorem ratio_up {x y : N M} {p q : QPos M}
    (h : x *ₘ p.den < p.num *ₘ y) (e : QLt p q) (hy : 0 < y) :
    x *ₘ q.den < q.num *ₘ y := by
  apply (mul_lt_cancel_right p.den_pos).mp
  have h₁ : x *ₘ q.den *ₘ p.den < p.num *ₘ q.den *ₘ y := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_strict_of_pos_right q.den_pos h
  exact IU823FO.trans h₁ (by simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_strict_of_pos_right hy e)

theorem marked_one (x y : N M) (hy : 0 < y) : marked (CutOne M) x y ↔ x < y := by
  rw [marked_iff (cutOne_mem M),and_iff_right hy]
  constructor
  · rintro ⟨q,hq,h⟩
    have e := ratio_up h ((rationalCut_has _ _).mp hq) hy
    simpa only [qOne,mul_one,one_mul] using e
  · intro h
    rcases zle x with e|hx
    · subst x
      let q : QPos M := ⟨1,S 1,next 0,IU823FO.trans (next 0) (next 1)⟩
      refine ⟨q,(rationalCut_has _ _).mpr ?_,?_⟩
      · simpa only [QLt,qOne,q,mul_one,one_mul] using (next (1 : N M))
      · simpa only [q,zero_mul,one_mul] using hy
    · let q : QPos M := ⟨x,y,hx,hy⟩
      have eq : cutHas (CutOne M) q := (rationalCut_has _ _).mpr
        (by simpa only [QLt,qOne,q,mul_one,one_mul] using h)
      exact numerical_cut_round (cutOne_mem M) eq

theorem marked_le_one {A : M.obj} (a : M.mem A (NumberCuts M)) (ha : M.sub A (CutOne M))
    {x y : N M} (m : marked A x y) : x < y := by
  obtain ⟨hy,q,hq,h⟩ := (marked_iff a _ _).mp m
  exact (marked_one _ _ hy).mp ((marked_iff (cutOne_mem M) _ _).mpr
    ⟨hy,q,ha _ hq,h⟩)

theorem marked_sum {A B : M.obj} (a : M.mem A (NumberCuts M)) (b : M.mem B (NumberCuts M))
    (x y : N M) (hy : 0 < y) :
    marked (CutAdd M A B) x y ↔
      ∃ i j e : N M, 0 < e ∧ (i = 0 ∨ marked A i e) ∧ (j = 0 ∨ marked B j e) ∧
        x *ₘ e < (i +ₘ j) *ₘ y := by
  rw [marked_iff (cutAdd_mem a b),and_iff_right hy]
  constructor
  · rintro ⟨q,hq,h⟩
    rcases (cutAdd_has a b q).mp hq with l|r|⟨p,t,l,r,g⟩
    · exact ⟨q.num,0,q.den,q.den_pos,.inr ((marked_pos a q).mpr l),.inl rfl,by rwa [p0]⟩
    · exact ⟨0,q.num,q.den,q.den_pos,.inl rfl,.inr ((marked_pos b q).mpr r),by rwa [zp]⟩
    · let den := p.den *ₘ t.den
      have hd : 0 < den := mul_pos p.den_pos t.den_pos
      let u : QPos M := ⟨p.num *ₘ t.den,den,mul_pos p.num_pos t.den_pos,hd⟩
      let v : QPos M := ⟨t.num *ₘ p.den,den,mul_pos t.num_pos p.den_pos,hd⟩
      have pu : QEq p u := by simp only [QEq,u,den,mul_left_comm,mul_comm]
      have tv : QEq t v := by simp only [QEq,v,den,mul_left_comm,mul_comm]
      exact ⟨u.num,v.num,den,hd,.inr ((marked_pos a u).mpr ((numerical_cut_congr a pu).mp l)),
        .inr ((marked_pos b v).mpr ((numerical_cut_congr b tv).mp r)),ratio_up h g hy⟩
  · rintro ⟨i,j,e,he,hi,hj,h⟩
    rcases zle i with ei|pi <;> rcases zle j with ej|pj
    · subst i; subst j
      rw [zp,zero_mul] at h
      exact (lt0 _ h).elim
    · subst i
      let q : QPos M := ⟨j,e,pj,he⟩
      have t := (marked_pos b q).mp (hj.resolve_left (Ne.symm (ne_of_lt pj)))
      exact ⟨q,(cutAdd_has a b q).mpr (.inr (.inl t)),by rwa [zp] at h⟩
    · subst j
      let q : QPos M := ⟨i,e,pi,he⟩
      have t := (marked_pos a q).mp (hi.resolve_left (Ne.symm (ne_of_lt pi)))
      exact ⟨q,(cutAdd_has a b q).mpr (.inl t),by rwa [p0] at h⟩
    · let p : QPos M := ⟨i,e,pi,he⟩
      let t : QPos M := ⟨j,e,pj,he⟩
      let q : QPos M := ⟨i +ₘ j,e,add_pos_left pi,he⟩
      have l := (marked_pos a p).mp (hi.resolve_left (Ne.symm (ne_of_lt pi)))
      have r := (marked_pos b t).mp (hj.resolve_left (Ne.symm (ne_of_lt pj)))
      obtain ⟨p',l',g⟩ := numerical_cut_round a l
      have eq : QEq q (qAdd p t) := by
        change (i +ₘ j) *ₘ (e *ₘ e) = (i *ₘ e +ₘ j *ₘ e) *ₘ e
        rw [← mul_assoc, add_mul]
      exact ⟨q,(cutAdd_has a b q).mpr (.inr (.inr ⟨p',t,l',r,
        (qEq_lt_left eq).mpr ((q_add_lt_right t).mpr g)⟩)), h⟩

theorem marked_series {G : M.obj} (g : Maps M M.omega (NumberCuts M) G) (x y : N M) :
    marked (CountableCutSum M G) x y ↔ ∃ i : N M, marked (SumTo M G i) x y := by
  rw [marked_iff (countableCutSum_mem g)]
  constructor
  · rintro ⟨hy,q,hq,h⟩
    obtain ⟨i,hi⟩ := (countableCutSum_has _ _).mp hq
    exact ⟨i,(marked_iff (sumTo_mem g i) _ _).mpr ⟨hy,q,hi,h⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨hy,q,hq,h⟩ := (marked_iff (sumTo_mem g i) _ _).mp hi
    exact ⟨hy,q,(countableCutSum_has _ _).mpr ⟨i,hq⟩,h⟩

end IU862.Native.Bridge
end
