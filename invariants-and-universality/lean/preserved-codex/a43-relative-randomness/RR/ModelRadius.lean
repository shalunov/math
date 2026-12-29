import RR.ModelWeighted
import RR.ModelReadRecord

/-! The weighted radius at a dyadic threshold 2^(-v). At precision n a
box x at j encloses 2^(v+2n) I_j between x and x+2. Several overlapping
boxes are allowed, as required for positive enumeration. The numerator
uses the upper endpoint in the positive part, producing a lower sum.
The high endpoint adds both the digit error and the geometric tail. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Radius
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {I : Real M} {d e v n m p q x y u : N M} {a b c o : Fn M}

def Box (I : Real M) (n i x : N M) := bit I (cp (cp n i) x) = 1

def Complete (I : Real M) := ∀ n i, ∃ x, Box I n i x

def Coherent (I : Real M) :=
  ∀ n m i x y, Box I n i x → Box I m i y →
    stretch x (ev m) ≤ stretch (plus y (S 1)) (ev n)

def Valid (I : Real M) (d : N M) :=
  ∀ i, i < lo d → Box I (lo d) i (look d i)

theorem table (h : Complete I) (n : N M) :
    ∃ d, lo d = n ∧ Valid I d := by
  obtain ⟨w,g⟩ := Consumer.finite_witness (P:=Box I n)
    (fun i j => (bitD (RV.const I) (((Num.const n).cp i).cp j)).eq (Num.const 1))
    n (fun i _ => h n i)
  have a : Inside (look w) := graph_exists (by fw)
  refine ⟨tab n (look w),lo_tab _ _,?_⟩
  unfold Valid
  rw [lo_tab]
  intro i l
  rw [look_tab a l]
  exact g _ l

theorem cut_small (x y : N M) : cut x y ≤ x := by
  rcases total x y with l|l
  · rw [(cut_le _ _).mpr l]
    exact zle _
  obtain ⟨t,rfl⟩ := apart (.inr l)
  rw [Exit.cut_plus]
  exact leQ _ _

theorem cut_covers (x y : N M) : x ≤ plus y (cut x y) := by
  rcases total x y with l|l
  · exact ll l (leP _ _)
  obtain ⟨t,rfl⟩ := apart (.inr l)
  rw [Exit.cut_plus]
  exact refl _

theorem cut_compare (l : stretch y p ≤ stretch (plus x (S 1)) q) :
    stretch (cut (pow p) (plus x (S 1))) q ≤
      stretch (plus (cut (pow q) (plus y (S 1))) (S 1)) p := by
  rcases total (pow p) (plus x (S 1)) with a|a
  · rw [(cut_le _ _).mpr a,zero_stretch]
    exact zle _
  obtain ⟨z,h⟩ := apart (.inr a)
  have t := stretch_mono p (cut_covers (pow q) (plus y (S 1)))
  rw [scaled_pow q p,h,stretch_add,add_assoc y,comm (S 1),stretch_add y] at t
  rw [h,Exit.cut_plus]
  exact drop_add (ll t (monoL _ l))

def digit (d i : N M) :=
  if i < lo d then cut (pow (ev (lo d))) (plus (look d i) (S 1)) else 0
def low (d : N M) := part (digit d) (lo d)
def high (d : N M) :=
  plus (plus (low d) (stretch (S 1) (ev (lo d)))) (pow (ev (lo d)))
def scale (d : N M) := plus (ev (lo d)) (ev (lo d))

theorem digitPC (p : Computes o a) (u : Computes o b) :
    Computes o (fun i => digit (a i) (b i)) :=
  u.iflt p.left ((shiftPC (kon 1) (p.left.add p.left)).cut
    ((p.look u).add (kon (S 1)))) (kon 0)

theorem digit_inside (d : N M) : Inside (digit d) :=
  (digitPC (o:=Null M) (kon d) ident).1

theorem digit_bound (d i : N M) : digit d i ≤ pow (ev (lo d)) := by
  unfold digit
  split
  · exact cut_small _ _
  exact zle _

theorem lowPC (p : Computes o a) : Computes o (fun i => low (a i)) :=
  partPC (s:=fun i => digit (a i)) p.left (digitPC (p.ap ident.left) ident.right)

theorem highPC (p : Computes o a) : Computes o (fun i => high (a i)) :=
  ((lowPC p).add (shiftPC (kon _) (p.left.add p.left))).add
    (shiftPC (kon _) (p.left.add p.left))

theorem consistent (h : Coherent I) (u : Valid I d) (v : Valid I e) :
    stretch (low d) (scale e) ≤ stretch (high e) (scale d) := by
  apply bounds (digit_inside d) (digit_inside e) (digit_bound d) (lo d) (lo e)
  intro i l
  by_cases k : i < lo d
  · rw [digit,digit,ite_eq_left l,ite_eq_left k]
    exact cut_compare (h _ _ i _ _ (v i l) (u i k))
  rw [digit,ite_eq_right k,zero_stretch]
  exact zle _

/-- Strict comparison of u/2^p to the radius. Side zero requests a
strict lower bound. Every other tag requests a strict upper bound. -/
def Enough (v t u p d : N M) :=
  if t = 0 then stretch u (plus v (scale d)) < stretch (low d) p
  else stretch (high d) p < stretch u (plus v (scale d))

def CutAt (I : Real M) (v t u p : N M) := ∃ d, Valid I d ∧ Enough v t u p d

def requests (d : N M) :=
  tab (lo d) (fun i => cp (cp (lo d) i) (look d i))

theorem requests_spec (d : N M) (I : Real M) : Shows (requests d) I ↔ Valid I d := by
  have h : Inside (fun i => cp (cp (lo d) i) (look d i)) := graph_exists (by fw)
  unfold Shows requests
  rw [lo_tab]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  rw [look_tab h l]
  rfl

def operator (M : Model.{u}) : Op M where
  live z := Enough (lo (lo z)) (lo (hi (lo z))) (lo (hi (hi (lo z))))
    (hi (hi (hi (lo z)))) (hi z)
  need z := requests (hi z)
  test := by
    have s := ident (o:=Null M) |>.right.left.add ident.right.left
    have b := shiftPC ident.left.right.right.left (ident.left.left.add (s.add s))
    have p := ident (o:=Null M) |>.left.right.right.right
    exact Finite.selectPC (Check.eq ident.left.right.left (kon 0))
      (Check.lt b (shiftPC (lowPC ident.right) p))
      (Check.lt (shiftPC (highPC ident.right) p) b)
  asks := Computes.tab (r:=fun z i => cp (cp (lo (hi z)) i) (look (hi z) i))
    ident.right.left ((ident.left.right.left.pair ident.right).pair
      (ident.left.right.look ident.right))

theorem cuts (I : Real M) (v t u p : N M) :
    bit (Listing.run (operator M) I) (cp v (cp t (cp u p))) = 1 ↔ CutAt I v t u p := by
  rw [Consumer.listed]
  simp only [Hits,Fires,operator,lo_cp,hi_cp,requests_spec,CutAt,and_comm]

theorem separated (h : Coherent I) (a : CutAt I v 0 u p) : ¬CutAt I v 1 u p := by
  rintro ⟨e,z,b⟩
  obtain ⟨d,l,c⟩ := a
  rw [Enough,ite_eq_left rfl] at c
  rw [Enough,ite_eq_right nz] at b
  have t := stretch_lt (scale e) c
  have s := stretch_lt (scale d) b
  rw [← stretch_assoc u,add_assoc,comm (scale d),← add_assoc,stretch_assoc u,
      stretch_swap (low d)] at t
  rw [stretch_swap (high e)] at s
  exact ir _ (tll (trans s t) (stretch_mono p (consistent h l z)))


theorem grows (x n : N M) : x ≤ stretch x n := by
  apply D.ind (r:=fun i => x ≤ stretch x i) _ _ _ n
  · exact (Num.const x).le (stretchD (Num.const _) (Num.norm (V.root M)))
  · rw [stretch_zero]; exact refl _
  intro i ih
  rw [stretch_s]
  exact ll ih (leP _ _)

theorem pow_mono (h : n ≤ m) : pow n ≤ pow m := by
  obtain ⟨b,rfl⟩ := apart h
  rw [pow,pow,stretch_assoc]
  exact grows _ _

theorem width (d : N M) :
    high d < plus (low d) (pow (S (S (ev (lo d))))) := by
  rw [high,add_assoc]
  apply strictR
  change plus (stretch (S 1) (ev (lo d))) (stretch 1 (ev (lo d))) < _
  rw [← stretch_add,pow,stretch_s,stretch_s,← stretch_add,← stretch_add]
  apply stretch_lt
  rw [show (1:N M) = S 0 from rfl,ps,p0,ps,p0,ps,ps,p0]
  exact next _

theorem located (h : Complete I) (l : x < y) (v p : N M) :
    CutAt I v 0 x p ∨ CutAt I v 1 y p := by
  obtain ⟨d,e,a⟩ := table h (S p)
  rcases split_lt (stretch x (plus v (scale d))) (stretch (low d) p) with t|t
  · exact .inl ⟨d,a,by rw [Enough,ite_eq_left rfl]; exact t⟩
  refine .inr ⟨d,a,?_⟩
  rw [Enough,ite_eq_right nz]
  have b : plus (S (S (ev (lo d)))) p ≤ plus v (scale d) := by
    apply ll _ (leQ _ _)
    rw [sp,sp,← ps,← ps,scale,e]
    exact monoR _ (by rw [evS]; exact monoS (monoS (leP _ _)))
  have c := stretch_lt p (width d)
  rw [stretch_add,pow,← stretch_assoc 1] at c
  apply tll c
  apply ll (sum_mono t (pow_mono b))
  rw [pow,← stretch_add,show (1:N M) = S 0 from rfl,ps,p0]
  exact stretch_mono _ (Sle.mpr l)

/-- Positive evidence that at least one scale lies strictly below the threshold. -/
def Gap (I : Real M) (i : N M) :=
  ∃ n x, i < n ∧ Box I n i x ∧ plus x (S 1) < pow (ev n)

theorem gapD (I : Real M) : LocalPred M (Gap I) := by
  intro Γ A i a
  apply D.exN
  apply D.exN
  let n := (Num.norm (V.last A)).up
  let x := Num.norm (V.last A.up)
  exact (a.up.up.lt n).and (((bitD (RV.const I) ((n.cp a.up.up).cp x)).eq
    (Num.const 1)).and ((x.add (Num.const _)).lt (stretchD (Num.const 1) (n.add n))))

theorem positive (h : Complete I) (g : ∃ j, Gap I j) (v : N M) : CutAt I v 0 0 0 := by
  obtain ⟨j,n,x,l,u,b⟩ := g
  obtain ⟨w,c,t⟩ := table h n
  let f := fun i => if i = j then x else look w i
  let d := tab n f
  have z : Inside f := graph_exists (by unfold f; fw)
  have r : lo d = n := lo_tab _ _
  have a : Valid I d := by
    unfold Valid
    rw [r]
    intro i p
    rw [look_tab z p]
    unfold f
    split
    · rename_i e
      rwa [e]
    exact c ▸ t i (by rwa [c])
  have s : 0 < digit d j := by
    rw [digit,r,ite_eq_left l,look_tab z l,show f j = x from ite_eq_left rfl,cutstep b]
    exact ltS.mpr (zle _)
  obtain ⟨m,e⟩ := apart (Sle.mpr l)
  have q := part_pos (digit_inside d) s
  refine ⟨d,a,?_⟩
  rw [Enough,ite_eq_left rfl,zero_stretch,stretch_zero,low,r,e]
  exact tll q (ll (grows _ _) (tail (digit_inside d) (digit_bound d) (S j) m).1)

theorem before_gap (a : Valid I d) (u : ∀ i, i < m → ¬Gap I i) :
    stretch (low d) (ev m) ≤ pow (scale d) := by
  have z : ∀ i, i < m → digit d i = 0 := by
    intro i l
    unfold digit
    split
    · rename_i q
      exact (cut_le _ _).mpr ((total _ _).resolve_right
        (fun h => u i l ⟨_,_,q,a i q,h⟩))
    rfl
  rw [scale,pow,stretch_assoc]
  exact part_after (digit_inside d) (digit_bound d) z _

/-- Positivity, consistency, locatedness and a safe radius bound.
The least scale is used only in the proof, never by the operator. -/
theorem radius_spec (h : Complete I) (a : Coherent I) (g : ∃ j, Gap I j) (v : N M) :
    CutAt I v 0 0 0 ∧ (∀ u p, CutAt I v 0 u p → ¬CutAt I v 1 u p) ∧
    (∀ x y p, x < y → CutAt I v 0 x p ∨ CutAt I v 1 y p) ∧
    ∃ j, Gap I j ∧ ¬CutAt I v 0 1 j := by
  obtain ⟨j,b,c⟩ := IU823FO.Machine.least (P:=Gap I)
    (gapD I (Num.norm (V.root M))) g
  refine ⟨positive h g v,fun _ _ => separated a,fun _ _ p l => located h l v p,j,b,?_⟩
  rintro ⟨d,l,t⟩
  rw [Enough,ite_eq_left rfl] at t
  have e := before_gap l c
  rw [ev,stretch_assoc] at e
  exact nlt (ll (grows _ _) (ll e (pow_mono (leQ _ _)))) t

end RR.Internal.Radius
