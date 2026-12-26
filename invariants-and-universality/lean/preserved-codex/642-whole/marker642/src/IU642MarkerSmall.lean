import IU642MarkerCategory

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

def Slack (x y : Real M) := ∀ n, num x y n < fac n
def Tail (x y : Real M) (q l : N M) := ∀ r, l ≤ r → band x y l r * q ≤ fac r
def Only (x y : Real M) (i : N M) := ∀ j, j ≠ i → bit x j = bit y j

theorem slack_closed (M : Model.{u}) :
    MSClosed (M:=M) (fun z => Slack (left z) (right z)) := by
  intro x h n
  obtain ⟨y,e,u⟩ := h (ev n)
  rw [num_same e.left e.right]
  exact u _

variable {F : Real M → Real M}

theorem tail_closed (cf : Continuous F) (q l : N M) :
    MSClosed (fun z => Tail (F (left z)) (F (right z)) q l) := by
  intro x h n le
  obtain ⟨a,fa⟩ := cf (left x) n
  obtain ⟨b,fb⟩ := cf (right x) n
  obtain ⟨y,e,u⟩ := h (ev (a+b))
  rw [band_same (fa _ (e.left.short (leP _ _))) (fb _ (e.right.short (leQ _ _)))]
  exact u _ le

theorem slack_patch (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y → Harm (F x) (F y)) (q : N M) (w : N M) :
    ∃ x y l m, Fits x w ∧ Slack x y ∧ lo w ≤ m ∧
      ∀ a b, Agree x a m → Agree y b m → Slack a b → Tail (F a) (F b) q l := by
  let P := fun z : Real M => Slack (left z) (right z)
  let T := fun l z => Tail (F (left z)) (F (right z)) q l
  have p : DefSet P := by
    intro Γ A x h
    unfold P Slack
    apply D.allN
    have n := Num.norm (V.last A)
    exact (dnum (dleft h.up) (dright h.up) n).lt (dfac n)
  have t : Local T := by
    intro Γ A n x a b
    unfold T Tail
    apply D.allN
    have r := Num.norm (V.last A)
    exact (a.up.le r).imp
      ((dmul (dband (df (dleft b.up)) (df (dright b.up)) a.up r) (Num.const _)).le (dfac r))
  have cover (z) (h : P z) : ∃ n, T n z := by
    apply tail_small (hf _ _ _)
    exact ⟨1,fun i => by rw [mulDef,one_mul]; exact le_of_lt (h i)⟩
  let z := join (padded w) (padded w)
  let u := initial z (ev (lo w))
  have pv : Viable P u := by
    refine ⟨z,initialFits _ _,?_⟩
    unfold P z Slack
    intro i
    rw [left_join,right_join,num_self]
    exact facPos _
  obtain ⟨v,l,a,⟨b,c,d⟩,h⟩ := cylinder_cover p t (slack_closed M) (tail_closed cf q) cover u pv
  have zz := (initialFits z (ev (lo w))).compare (c.restrict a)
  have e : Agree z b (ev (lo w)) := by simpa only [initial,lo_tab] using zz
  have ew := e.left
  unfold z at ew
  rw [left_join] at ew
  let m := lo v + lo w
  refine ⟨left b,right b,l,m,(paddedFits _).transfer ew (refl _),d,leQ _ _,?_⟩
  intro x y hx hy sl
  have vb : Agree b (join x y) (lo v) := by
    intro i hi
    have im : i < m := tll hi (leP _ _)
    rcases parity i with ⟨j,rfl|rfl⟩
    · exact (left_bit b _).symm.trans ((hx _ (llt (leP _ _) im)).trans (join_spec _ _ j).1.symm)
    · exact (right_bit b _).symm.trans
        ((hy _ (llt (leP _ _) (trans (next _) im))).trans (join_spec _ _ j).2.symm)
  have ok : P (join x y) := by rwa [show P (join x y) = Slack (left (join x y)) (right (join x y)) from rfl,left_join,right_join]
  have u' := h _ (c.transfer vb (refl _)) ok
  unfold T at u'
  rwa [left_join,right_join] at u'

theorem few {x y : Real M} {l i r : N M} (li : l ≤ i) (ir' : i < r)
    (h : ∀ j, l ≤ j → j ≠ i → bit x j = bit y j) :
    band x y l r * S i ≤ fac r := by
  apply inRange (Sle.mpr ir') (P:=fun r => band x y l r * S i ≤ fac r)
  · mdef
  · rw [bandSucc,bandZero x y li (fun j e u => h j e (ne_of_lt u)),
      ite_eq_right (nlt li),zero_mul,zero_add,facS]
    apply mulMono
    unfold delta; split
    · exact zle _
    exact refl _
  intro j e _ a
  have ij := Sle.mp e
  have lj := ll li (le_of_lt ij)
  rw [bandSucc,ite_eq_right (nlt lj),delta,ite_eq_left (h j lj (Ne.symm (ne_of_lt ij))),
    add_zero,mul_right_comm,facS]
  exact mulMono a _

theorem slack_join {x y : Real M} {l i : N M} (li : l ≤ i) (fi : fac l ≤ i)
    (u : ∀ n, n ≤ l → num x y n < fac n)
    (h : ∀ j, l ≤ j → j ≠ i → bit x j = bit y j) : Slack x y := by
  intro r
  rcases total r l with k|k
  · exact u _ k
  apply (mul_lt_mul_iff_left₀ (facPos l)).mp
  rw [bandSplit x y (le_of_lt k)]
  have b : band x y l r * fac l < fac r := by
    rcases total r i with ri|ri
    · rw [bandZero x y (le_of_lt k) (fun j w g => h j w (ne_of_lt (tll g ri))),zero_mul]
      exact facPos _
    have v := few li ri h
    rcases casesN (band x y l r) with z|⟨a,z⟩
    · rw [z,zero_mul]; exact facPos _
    have nz' : 0 < band x y l r := by rw [z]; exact sPos _
    exact tll (mul_lt_mul_of_pos_left (llt fi (next _)) nz') v
  have le : num x y l + 1 ≤ fac l := by rw [addOne]; exact Sle.mpr (u _ (refl _))
  calc
    _ < num x y l * fac r + fac r := strictR _ b
    _ = (num x y l + 1) * fac r := by ring
    _ ≤ fac l * fac r := mulMono le _
    _ = _ := mul_comm _ _

def splice (y x : Real M) (l : N M) :=
  tape (fun i => if i < l then bit y i else bit x i)
theorem splice_bit (y x : Real M) (l i : N M) :
    bit (splice y x l) i = if i < l then bit y i else bit x i := by
  have a := Num.norm (V.root M)
  have d : Inside (fun i => if i < l then bit y i else bit x i) :=
    graph_exists (Num.cond (a.lt (Num.const l)) ((FnV.fixed (bitIn y)).call a)
      ((FnV.fixed (bitIn x)).call a))
  rw [splice,d.bit_tape]
  split <;> exact bit_bool _ _

theorem bandTri (x y z : Real M) {l r : N M} (h : l ≤ r) :
    band x z l r ≤ band x y l r + band y z l r := by
  apply inRange h (P:=fun i => band x z l i ≤ band x y l i + band y z l i)
  · mdef
  · rw [bandInit,bandInit,bandInit,add_zero]
  intro i hi _ ih
  have a : delta x z i ≤ delta x y i + delta y z i := by
    unfold delta
    by_cases q : bit x i = bit y i
    · rw [q,ite_eq_left rfl,zero_add]
    rw [ite_eq_right q]
    split
    · exact zle _
    · exact leP _ _
  rw [bandSucc,bandSucc,bandSucc,ite_eq_right (nlt hi),ite_eq_right (nlt hi),ite_eq_right (nlt hi)]
  calc
    _ ≤ (band x y l i + band y z l i) * S i + (delta x y i + delta y z i) :=
      add_le_add (mulMono ih _) a
    _ = _ := by ring

theorem bandFlip (x y : Real M) {l r : N M} (h : l ≤ r) : band x y l r = band y x l r :=
  bandAgree _ _ _ _ h (fun _ _ _ => eq_comm)

theorem bandInitial {x y : Real M} {l r : N M} (h : l ≤ r) (a : Agree x y l) :
    band x y l r = num x y r := by
  have e := bandSplit x y h
  rw [num_same a (show Agree y y l from fun _ _ => rfl),num_self,zero_mul,zero_add] at e
  exact anti ((mul_le_mul_iff_left₀ (facPos l)).mp (le_of_eq e.symm))
    ((mul_le_mul_iff_left₀ (facPos l)).mp (le_of_eq e))

theorem bridge_tail {x y z : Real M} {l q : N M} (a : Agree x y l)
    (b : Tail x z (q+q) l) (c : Tail y z (q+q) l) (n : N M) :
    num x y n * q ≤ fac n := by
  rcases total n l with t|t
  · rw [num_same (a.short t) (show Agree y y n from fun _ _ => rfl),num_self,zero_mul]
    exact zle _
  have u := le_of_lt t
  have h := add_le_add (b n u) (c n u)
  rw [bandFlip y z u,← add_mul] at h
  rw [← bandInitial u a]
  apply (mul_le_mul_iff_left₀ (show (0:N M) < 2 by rw [twoDef,addOne]; exact sPos _)).mp
  rw [mul_assoc, mul_two q,mul_two]
  exact ll (mulMono (bandTri x z y u) _) h

/-- On a smaller cylinder, each sufficiently late change at just one
coordinate has image distance at most 1/q. The slack in the two-stream
forcing leaves room for an extra disagreement of cost 1/(i+1). -/
theorem small_flip (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y → Harm (F x) (F y)) (q : N M) (w : N M) :
    ∃ v, Pre w v ∧ ∀ x y, Fits x v → Fits y v →
      ∀ i, lo v ≤ i → Only x y i → ∀ n, num (F x) (F y) n * q ≤ fac n := by
  obtain ⟨a,b,l,m,fit,sl,wm,h⟩ := slack_patch df cf hf (q+q) w
  obtain ⟨d,ct⟩ := cf a l
  let r := S (m + (fac m + d))
  have mr : m < r := ltS.mpr (leP _ _)
  have fr : fac m ≤ r := ll (leP _ _) (ll (leQ _ _) (le_of_lt (next _)))
  have dr : d ≤ r := ll (leQ _ _) (ll (leQ _ _) (le_of_lt (next _)))
  obtain ⟨len,g⟩ := extend_word fit r (llt wm mr)
  let v := put w (initial a r)
  refine ⟨v,prePut _ _,?_⟩
  intro x y u t i hi e
  rw [len] at hi
  have ax := g.compare u
  have ay := g.compare t
  rw [len] at ax ay
  let z := splice b x m
  have bz : Agree b z m := by
    intro j hj
    rw [show z = splice b x m from rfl,splice_bit,ite_eq_left hj]
  have u' (p : Real M) (ap : Agree a p r) (o : Only x p i) :
      Tail (F p) (F z) (q+q) l := by
    have am := ap.short (le_of_lt mr)
    apply h _ _ am bz
    apply slack_join (ll (le_of_lt mr) hi) (ll fr hi)
    · intro n hn
      rw [num_same (am.flip.short hn) (bz.flip.short hn)]
      exact sl _
    intro j hj ne
    rw [show z = splice b x m from rfl,splice_bit,ite_eq_right (nlt hj)]
    exact (o _ ne).symm
  exact bridge_tail ((ct _ (ax.short dr)).flip.chain (ct _ (ay.short dr)))
    (u' x ax (fun _ _ => rfl)) (u' y ay e)
end IU823FO.CM642
