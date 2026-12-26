import IU884Model
import IU823Strategies
import IU823Join

namespace InvariantsUniversality.Internal884.Bind
open IU823FO IU823FO.Address Classical ZF
noncomputable section
universe u
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

section
variable {A : Model.{u}} {p q p' q' : Fn A}

def deal (p q : Fn A) (i : N A) :=
  if hi (div2 i) = 0 then p (lo (div2 i)) else q (lo (div2 i))

theorem first (p q : Fn A) (i : N A) : deal p q (ev i) = p i := by
  simp only [deal,div_even,hi_cp,lo_cp,ite_true]
theorem second (p q : Fn A) (i : N A) : deal p q (S (ev i)) = q i := by
  simp only [deal,div_odd,hi_cp,lo_cp,ite_eq_right nz]

theorem divD {Γ : Type u} {B : Ctx A Γ} {f : Γ → N A} (d : Num B f) :
    Num B (fun x => div2 (f x)) := by
  unfold div2 toggle
  fx

theorem deals (a : Inside p) (b : Inside q) : Inside (deal p q) := by
  obtain ⟨_,rfl⟩ := a.repr
  obtain ⟨_,rfl⟩ := b.repr
  apply graph_exists
  unfold deal
  repeat' first | with_reducible apply divD | fo7

def moment (t : Prop) (n : N A) := if t then ev n else S (ev n)

def Prior (t : Prop) (i : N A) (h : A.obj) :=
  ∃ a b n, i = key t (val A a) (val A b) n ∧
    Seg (deal (val A a) (val A b)) (moment t n) h

def decodeKey (t : Prop) (i : N A) := pick A.empty (Prior t i)

theorem decodeKeyD (t : Prop) {Γ : Type u} {B : Ctx A Γ} {f : Γ → N A} (d : Num B f) :
    V B (fun x => decodeKey t (f x)) := by
  apply V.pick (r:=fun x => Prior t (f x)) (V.const _)
  unfold Prior Seg deal moment key ev
  by_cases h : t <;> simp only [h,ite_true,ite_false] <;>
    repeat' first | with_reducible apply divD | fo7

theorem past {n m : N A} {t : Prop} (a : Inside p) (b : Inside q)
    (c : Inside p') (d : Inside q') (e : key t p q n = key t p' q' m) :
    n = m ∧ ∀ i, i < moment t n → deal p q i = deal p' q' i := by
  have aux (h : cp n (history p q n) = cp m (history p' q' m)) :
      n = m ∧ ∀ i, i < ev n → deal p q i = deal p' q' i := by
    obtain ⟨rfl,k⟩ := cp_inj h
    have f := (history_exact a b c d _).mp k
    have l (j : N A) (g : ev j < ev n) : j < n := by
      exact (split_lt j n).resolve_right (fun u => nlt (ll (monoL _ u) (monoR _ u)) g)
    refine ⟨rfl,fun i g => ?_⟩
    rcases parity i with ⟨j,rfl|rfl⟩
    · rw [first,first,(f j (l j g)).1]
    rw [second,second,(f j (l j (IU823FO.trans (IU823FO.next _) g))).2]
  unfold key at e
  unfold moment
  by_cases h : t
  · simp only [ite_eq_left h] at e ⊢
    exact aux e
  simp only [ite_eq_right h] at e ⊢
  obtain ⟨k,u⟩ := cp_inj e
  obtain ⟨rfl,v⟩ := aux k
  refine ⟨rfl,fun i g => ?_⟩
  rcases ltS.mp g with rfl|w
  · rw [first,first,u]
  exact v _ w

theorem decodeKey_eq {t : Prop} {n : N A} {h : A.obj} (a : Inside p) (b : Inside q)
    (g : Seg (deal p q) (moment t n) h) : decodeKey t (key t p q n) = h := by
  obtain ⟨f,rfl⟩ := a.repr
  obtain ⟨k,rfl⟩ := b.repr
  refine pick_spec (p:=Prior t _) ⟨f,k,n,rfl,g⟩ ?_
  rintro z ⟨u,v,m,e,l⟩
  obtain ⟨rfl,w⟩ := past a b (fnVal _ u) (fnVal _ v) e
  exact (g.agree l w).symm

def paid (W r : A.obj) := ∃ f g, A.mem (A.ordered f g) W ∧
  IU823FO.Graph (deal (val A f) (val A g)) r

theorem paidSet (W U : A.obj) : ∃ B, ∀ r, A.mem r B ↔ A.mem r U ∧ paid (A:=A) W r := by
  apply IU823FO.sep
  unfold paid IU823FO.Graph deal
  repeat' first | with_reducible apply divD | fo7

theorem paid_iff {r W : A.obj} (h : IU823FO.Graph (deal p q) r)
    (typed : ∀ z, A.mem z W → ∃ a b, pairPlay (M:=A) a b z) :
    paid (A:=A) W r ↔ ∃ z, pairPlay p q z ∧ A.mem z W := by
  constructor
  · rintro ⟨f,g,d,l⟩
    obtain ⟨a,b,u,v,ha,hb,e⟩ := typed _ d
    obtain ⟨rfl,rfl⟩ := IU823FO.op_inj (M:=A) e
    rw [ha.fun_eq,hb.fun_eq] at l
    have k := l.fun_eq.symm.trans h.fun_eq
    have pa : a = p := funext fun i => by
      simpa only [first] using congrFun k (ev i)
    have qb : b = q := funext fun i => by
      simpa only [second] using congrFun k (S (ev i))
    subst a b
    exact ⟨_,⟨_,_,ha,hb,rfl⟩,d⟩
  rintro ⟨_,⟨f,g,a,b,rfl⟩,d⟩
  exact ⟨f,g,d,by rwa [a.fun_eq,b.fun_eq]⟩
end

variable {M : Type u} [lang.Structure M] [ZF M]

theorem parity_test (i : Index M) : Even i.v ↔ hi (div2 i) = 0 := by
  have flip (j : Index M) : hi (div2 (S j)) = 0 ↔ ¬ hi (div2 j) = 0 := by
    rw [div_step,toggle]
    split <;> simp_all only [hi_cp,nz,not_true_eq_false,not_false_eq_true]
  constructor
  · rintro ⟨t,_,z,f,h⟩
    have k : ∀ j : Index M, (model M).mem j.v t ↔ hi (div2 j) = 0 := by
      apply D.ind
      · repeat' first | with_reducible apply divD | fo7
      · have e : hi (div2 (0 : Index M)) = 0 := by
          simpa only [ev0] using (div_even (0 : Index M) ▸
            (hi_cp (0 : Index M) 0) : hi (div2 (ev (0 : Index M))) = 0)
        exact iff_of_true z e
      · intro j a
        exact (f _ _ j.ok (mem_succ _)).trans ((not_congr a).trans (flip j).symm)
    exact (k i).mp h
  · intro h
    obtain ⟨t,g⟩ := IU823FO.sep (M:=model M) (model M).omega
      (p:=fun x => hi (div2 (asN (model M) x)) = 0)
      (by repeat' first | with_reducible apply divD | fo7)
    have a (j : Index M) : j.v ∈ₘ t ↔ hi (div2 j) = 0 :=
      (g _).trans (by rw [asN_v,and_iff_right j.ok])
    have b := (a (ev 0)).mpr (by rw [div_even,hi_cp])
    rw [ev0] at b
    refine ⟨t,fun _ e => ((g _).mp e).1,b,?_,(a _).mpr h⟩
    intro x y hx d
    have eq : y = succ x := ZF.ext fun z => (d z).trans (mem_succ x z).symm
    subst y
    let j : Index M := ⟨x,hx⟩
    exact (a (S j)).trans ((flip j).trans (not_congr (a j).symm))

theorem graphMap {p : Fn (model M)} {r : M} (g : IU823FO.Graph p r) : MapOn r ωₘ ωₘ := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,e⟩ := (g _).mp hz
    exact ⟨_,_,i.ok,(p i).ok,op_spec.mpr e⟩
  · intro x hx
    exact ⟨_,edge_iff.mpr ((g _).mpr ⟨⟨_,hx⟩,rfl⟩)⟩
  · intro x y z h k
    obtain ⟨i,a⟩ := (g _).mp (edge_iff.mp h)
    obtain ⟨j,b⟩ := (g _).mp (edge_iff.mp k)
    obtain ⟨u,v⟩ := op_inj a
    obtain ⟨w,t⟩ := op_inj b
    obtain rfl := N.ext (u.symm.trans w)
    exact v.trans t.symm

theorem segment {p : Fn (model M)} {r h : M} {n : Index M}
    (g : IU823FO.Graph p r) (s : MapOn h n.v ωₘ) (k : Sub h r) : Seg p n h := by
  intro z
  constructor
  · intro hz
    obtain ⟨i,e⟩ := (g _).mp (k _ hz)
    change z = op i.v (p i).v at e
    subst z
    exact ⟨i,(s.val (edge_iff.mpr hz)).1,rfl⟩
  · rintro ⟨i,d,rfl⟩
    obtain ⟨y,hy⟩ := s.2.1 _ d
    have e := (graphMap g).2.2 _ _ _ (edge_iff.mpr (k _ (edge_iff.mp hy)))
      (edge_iff.mpr ((g _).mpr ⟨i,rfl⟩))
    exact edge_iff.mp (e ▸ hy : edge h i.v (p i).v)

theorem answer {s h m : M} (a : Strategy s) (b : edge s h m) :
    (asN (model M) (read (model M) s h)).v = m := by
  have e : read (model M) s h = m := pick_spec (p:=(model M).atPair s h)
    (edge_iff.mp b) (fun z hz => a.2.2 h z m (edge_iff.mpr hz) b)
  obtain ⟨_,_,_,hm,t⟩ := a.1 _ (edge_iff.mp b)
  obtain ⟨_,rfl⟩ := op_inj (op_spec.mp t)
  rw [e,asN_v (M:=model M) ⟨_,hm⟩]

theorem strategy {W B s : M} {t : Prop}
    (typed : ∀ z, z ∈ₘ W → ∃ p q, pairPlay (M:=model M) p q z)
    (pay : ∀ r, r ∈ₘ B ↔ r ∈ₘ power (prod ωₘ ωₘ) ∧ paid (A:=model M) W r)
    (wins : Internal884.Wins t B s) : IU823FO.Wins (model M) W t := by
  let f : Fn (model M) := fun i => asN (model M) (read (model M) s (decodeKey t i))
  have inside : Inside f := graph_exists
    (Num.norm ((V.const _).rd (decodeKeyD t (Num.norm (V.root _)))))
  refine ⟨f,inside,?_⟩
  intro p q a b follows
  obtain ⟨r,g⟩ := deals a b
  have l : r ∈ₘ power (prod ωₘ ωₘ) := by
    apply power_spec.mpr
    intro z hz
    obtain ⟨i,rfl⟩ := (g _).mp hz
    exact op_mem.mpr ⟨i.ok,(deal p q i).ok⟩
  refine (paid_iff g typed).symm.trans
    ((and_iff_right l).symm.trans ((pay r).symm.trans (wins.2 r (graphMap g) ?_)))
  intro x hx turn h m hh k e
  let u : Index M := ⟨x,hx⟩
  have same : hi (div2 u) = 0 ↔ t := (parity_test u).symm.trans turn
  obtain ⟨n,c⟩ := parity u
  have j : u = moment t n := by
    unfold moment
    rcases c with c|c
    · rw [c,div_even,hi_cp] at same
      rw [ite_eq_left (same.mp rfl),c]
    rw [c,div_odd,hi_cp] at same
    rw [ite_eq_right (mt same.mpr nz),c]
  have hist : Seg (deal p q) (moment t n) h :=
    j ▸ (segment (n:=u) g hh k)
  have eq : deal p q u = f (key t p q n) := by
    rw [j]
    unfold moment key
    by_cases ht : t
    · simpa only [ite_eq_left ht,first] using follows n
    simpa only [ite_eq_right ht,second] using follows n
  have mm : (deal p q u).v = m := by
    rw [eq]
    unfold f
    rw [decodeKey_eq a b hist]
    exact answer wins.1 e
  exact edge_iff.mpr ((g _).mpr ⟨u,congrArg (op x) mm.symm⟩)

theorem history_AD (ad : Internal884.AD M) : IU823FO.AD (model M) := by
  intro W typed
  obtain ⟨B,pay⟩ := paidSet (A:=model M) W (prod ωₘ ωₘ |> power)
  have k : ∀ r, r ∈ₘ B → MapOn r ωₘ ωₘ := by
    intro r hr
    obtain ⟨_,_,_,_,g⟩ := (pay _).mp hr
    exact graphMap g
  rcases ad B k with ⟨s,h⟩|⟨s,h⟩
  · exact .inl (strategy typed pay h)
  exact .inr (strategy typed pay h)

end
end InvariantsUniversality.Internal884.Bind
