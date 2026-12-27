import IU8113Positive
import J821Residual

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


variable {k : N M} {q : Fn M}
def width (k t i : N M) := plus (exponent k i) (lo t)

def batchHit (k t i : N M) := Hit (finiteOpen t) (exponent k i) (width k t i)
def place (k t i : N M) (f : Fn M) :=
  (∀ w, batchHit k t i w → Level (lo t) (f w)) ∧
  ∀ w v, batchHit k t i w → batchHit k t i v → f w = f v → w = v

variable {Γ : Type u} {G : Ctx M Γ} {i t w : Γ → N M}

theorem widthD (k : N M) (a : Num G t) (b : Num G i) :
    Num G (fun x => width k (t x) (i x)) := (expD (Num.const _) b).add a.lo

theorem batchHitD (k : N M) (a : Num G t) (b : Num G i) (c : Num G w) :
    D G (fun x => batchHit k (t x) (i x) (w x)) :=
  hitD (finiteOpenD a) (expD (Num.const _) b) (widthD _ a b) c

theorem places (ad : AD M) (h : Inside q) (l : Safe k q) :
    ∃ g, ∀ i, place k (q i) i (IU821FO.row M g i) := by
  apply choice_sequence (P:=fun i => place k (q i) i) ad
  · intro Γ A i f b d
    let a := (FnV.fixed h).call b
    let u := Num.norm (V.last A)
    let v := Num.norm (V.last A.up)
    apply D.and
    · apply D.allN
      exact (batchHitD k a.up b.up u).imp (levelD a.up.lo (d.up.call u))
    apply D.allN
    apply D.allN
    exact (batchHitD k a.up.up b.up.up u.up).imp
      ((batchHitD k a.up.up b.up.up v).imp
        (((d.up.up.call u.up).eq (d.up.up.call v)).imp (u.up.eq v)))
  intro i
  have s := (bound_iff _ _).mp (l i) (width k (q i) i)
  rw [show pow (width k (q i) i) = stretch (pow (lo (q i))) (exponent k i) from by
    rw [width,comm,pow,stretch_assoc]; rfl] at s
  obtain ⟨g,t⟩ := (embeds_iff (hit_count (finiteOpen (q i)) (exponent k i)
    (width k (q i) i)) (level_count (lo (q i)))).mpr (cancel_stretch s)
  exact ⟨_,fnVal M g,t⟩

def tag (k : N M) (g : M.obj) (j v : N M) :=
  if v < exponent k (lo j) then (if v = plus k (lo j) then 1 else 0)
  else bit (unword (IU821FO.row M g (lo j) (hi j))) (cut v (exponent k (lo j)))

theorem tagD (k : N M) (g : M.obj) (b : Num G i) :
    FnV G (fun x => tag k g (i x)) := by
  let u := Num.norm (V.last G)
  let e := (expD (Num.const k) b.up.lo)
  exact Num.cond (u.lt e)
    (Num.cond (u.eq ((Num.const k).add b.up.lo)) (Num.const _) (Num.const _))
    (bitD (unwordD ((rowD (V.const g) b.up.lo).call b.up.hi)) (u.cut e))

theorem tag_lt (k i : N M) : plus k i < exponent k i :=
  strictR _ (tll (next i) (leP _ _))

theorem tag_inj {g : M.obj} {j l : N M}
    (e : ∀ i, place k (q i) i (IU821FO.row M g i))
    (a : batchHit k (q (lo j)) (lo j) (hi j))
    (b : batchHit k (q (lo l)) (lo l) (hi l))
    (s : ∀ v, v < width k (q (lo j)) (lo j) → v < width k (q (lo l)) (lo l) →
      (tag k g j v ≠ 0 ↔ tag k g l v ≠ 0)) : j = l := by
  have z (u v : N M) (r : lo u < lo v) :
      ∃ t, t < width k (q (lo u)) (lo u) ∧ t < width k (q (lo v)) (lo v) ∧
        tag k g u t ≠ 0 ∧ tag k g v t = 0 := by
    have h := strictR k r
    have t := trans h (tag_lt _ _)
    refine ⟨_,tll (tag_lt _ _) (leP _ _),tll t (leP _ _),?_,?_⟩
    · rw [tag,ite_eq_left (tag_lt _ _),ite_eq_left rfl]
      exact sn _
    · rw [tag,ite_eq_left t,ite_eq_right (ne_of_lt h)]
  have h : lo j = lo l := by
    rcases total (lo j) (lo l) with (d|d)|d
    · exact d
    · obtain ⟨v,p,r,u,y⟩ := z j l d
      exact ((s v p r).mp u y).elim
    · obtain ⟨v,p,r,u,y⟩ := z l j d
      exact ((s v r p).mpr u y).elim
  rw [← h] at b
  let f := IU821FO.row M g (lo j)
  obtain ⟨x,dx⟩ := (e _).1 _ a
  obtain ⟨y,dy⟩ := (e _).1 _ b
  have r : Agree x y (lo (q (lo j))) := by
    intro t ht
    let u := exponent k (lo j)
    have d := strictR u ht
    have o := s (plus u t) d (by rw [← h]; exact d)
    unfold tag at o
    rw [← h,ite_eq_right (nlt (leP u t)),ite_eq_right (nlt (leP u t)),cut_plus,dx,dy] at o
    rw [← agreeCyl (unword_cyl (Cyl x (lo (q (lo j))))) t ht,
      ← agreeCyl (unword_cyl (Cyl y (lo (q (lo j))))) t ht] at o
    have e0 : bit x t = 0 ↔ bit y t = 0 := by simpa only [not_not] using not_congr o
    rw [← bit_bool x t,← bit_bool y t]
    simp only [IU823FO.bool,e0]
  have a1 := (e _).2 _ _ a b (dx.trans ((cyl_eq r).trans dy.symm))
  exact (IU882.split_all _).symm.trans (by rw [h,a1,IU882.split_all])

theorem safe_payment (ad : AD M) (h : Inside q) (l : Safe k q) :
    ∃ A L W T X, IU222FO.Budget M A L W k ∧ IU222FO.distinct M A L T ∧
      ∀ r : Real M, (∃ i, Banned (q i) r) →
        ∃ j : N M, M.mem j.v A ∧ ∀ t, t < val M L j →
          bit r (val M T (cp j t)) = bit (IU222FO.row M X j.v) t := by
  obtain ⟨g,p⟩ := places ad h l
  let len := fun j => width k (q (lo j)) (lo j)
  let a := Num.norm (V.root M)
  obtain ⟨A,d⟩ := sep M.omega (p:=fun u =>
    batchHit k (q (lo (asN M u))) (lo (asN M u)) (hi (asN M u)))
    (batchHitD k ((FnV.fixed h).call a.lo) a.lo a.hi)
  have active (j : N M) : M.mem j.v A ↔ batchHit k (q (lo j)) (lo j) (hi j) := by
    rw [d,asN_v,and_iff_right j.ok]
  obtain ⟨L,e⟩ := seq_exists M (f:=fun j => (len j).v)
    (widthD k ((FnV.fixed h).call a.lo) a.lo).v
  have eq (j) : val M L j = len j := by rw [val,e,asN_v]
  obtain ⟨W,w⟩ := seq_exists M (f:=fun j => (tape (tag k g j)).v) (tagD k g a).tape.v
  have pay (j t : N M) : M.mem t.v (read M W j.v) ↔ tag k g j t ≠ 0 := by
    rw [w]
    exact ((tagD k g (G:=base M) (Num.const j)).internal M.empty).spec.2 t
  obtain ⟨T,f⟩ := seq_exists M (f:=fun j => (hi j).v) a.hi.v
  have pos (j t) : val M T (cp j t) = t := by rw [val,f,hi_cp,asN_v]
  obtain ⟨X,x⟩ := seq_exists M (f:=fun j => (unword (hi j)).v) (unwordD a.hi).v
  refine ⟨A,L,W,T,X,⟨?_,?_⟩,?_,?_⟩
  · intro j _
    rw [eq]
    have a' := ll (leP k (lo j)) (le_of_lt (tag_lt _ _))
    refine ⟨ll a' (leP _ _),fun t ht => ?_⟩
    rw [pay,tag,ite_eq_left (tll ht a'),ite_eq_right (ne_of_lt (tll ht (leP _ _)))]
    exact fun g' => g' rfl
  · intro j m u v r
    apply byContradiction
    intro n
    apply ne_of_lt r
    apply tag_inj p ((active _).mp u) ((active _).mp v)
    intro t a' b'
    rw [← pay,← pay]
    exact not_not.mp fun c => n ⟨t,by rwa [eq],by rwa [eq],c⟩
  · intro j _ t u _ _ y
    rwa [IU222FO.ix,IU222FO.ix,pos,pos] at y
  rintro r ⟨i,w',m,v⟩
  let n := width k (q i) i
  let j := cp i (Cyl r n)
  have b : batchHit k (q i) i (Cyl r n) :=
    ⟨r,rfl,w',ll (show lo w' ≤ w' from by have h' := cpL (lo w') (hi w'); rwa [IU882.split_all] at h') (ll (le_of_lt m.1) (leQ _ _)),(finiteOpen_mark _ _ _).mpr m,v⟩
  refine ⟨j,(active _).mpr (by simp only [j,lo_cp,hi_cp]; exact b),fun t u => ?_⟩
  rw [pos,IU222FO.row,x,view_eq,show hi j = Cyl r n from hi_cp _ _]
  rw [eq] at u
  apply agreeCyl (unword_cyl _)
  simpa only [len,j,lo_cp] using u

theorem prefix_to_fair (ad : AD M) {P : Real M → Prop}
    (h : ∀ k : N M, Thin (fun r => ¬ P r) k) : Fair P := by
  intro k
  obtain ⟨E,b,c⟩ := h (exponent k 0)
  obtain ⟨q,t,u,v⟩ := batches b
  obtain ⟨A,L,W,T,X,B,d,e⟩ := safe_payment ad t u
  exact ⟨A,L,W,T,X,B,d,fun r p => e _ (v _ (c r p))⟩

theorem fair_iff_prefix (ad : AD M) (P : Real M → Prop) :
    Fair P ↔ ∀ k : N M, Thin (fun r => ¬ P r) k :=
  ⟨fair_to_prefix,prefix_to_fair ad⟩

end IU8113
