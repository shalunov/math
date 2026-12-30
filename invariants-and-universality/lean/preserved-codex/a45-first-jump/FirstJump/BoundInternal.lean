import FirstJump.MassInternal
import FirstJump.PackedInternal
import RR.ModelPairSplit
import RR.ModelCrossCaps

/-! Conditional observation bounds by finite charges in the model. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Reading
noncomputable section
namespace FirstJump.BoundInternal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
variable {P Q : Real M → Prop} {g : Fn M} {n k m b : N M}

theorem split_exists (z : Real M) : ∃ x y, z = join x y := by
  let i := Num.norm (V.root M)
  have r : Inside (fun j => bit z (ev j)) := graph_exists (bitD (RV.const z) (i.add i))
  have s : Inside (fun j => bit z (S (ev j))) := graph_exists (bitD (RV.const z) (i.add i).s)
  refine ⟨tape (fun j => bit z (ev j)), tape (fun j => bit z (S (ev j))), Real.by_bit ?_⟩
  intro a
  rcases parity a with ⟨j,rfl|rfl⟩
  · rw [ev,(join_spec _ _ j).1,r.bit_tape,bit_bool]; rfl
  rw [ev,(join_spec _ _ j).2,s.bit_tape,bit_bool]; rfl

def fiber (P : Real M → Prop) (x : Real M) (y : Real M) := P (join x y)
theorem fiberR (d : Region M P) (x : Real M) : Region M (fiber P x) :=
  fun v => d ((RV.const _).join v)
theorem fiberL (l : Local (ev n) P) (x : Real M) : Local n (fiber P x) :=
  fun _ _ h => l _ _ (join_agree (fun _ _ => rfl) h)

theorem fsD (d : Region M P) (n : N M) (v : Inside g) :
    SeqDef M (fun i => slice (fiber P (sample (g i))) n) := by
  intro Γ A i j a b
  apply IU823FO.D.exR
  let y := RV.view (V.last A)
  exact (b.up.eq (cylD y (Num.const _))).and
    (d ((sampleD ((FnV.fixed v).call a.up)).join y))

theorem fsIn (d : Region M P) (n : N M) (v : Inside g) :
    Inside (fun i => size (fun y => P (join (sample (g i)) y)) n) :=
  graph_exists (SeqDef.size (F:=fun i => slice (fiber P (sample (g i))) n) (fsD d n v) (Num.norm (V.root _)))

theorem split_sum (d : Region M P) (l : Local (ev n) P)
    (v : Inside g) (u : Lists (Level n) (pow n) g) :
    size P (ev n) = sigma (pow n) (fun i => size (fun y => P (join (sample (g i)) y)) n) := by
  have a := pile_card (fsD d n v) (fsIn d n v) (n:=pow n)
    (fun _ _ => size_card (fiberR d _) _)
  let h := fun i => Cyl (join (sample (g (lo i))) (sample (hi i))) (ev n)
  let j := Num.norm (V.root M)
  have t : Inside h := graph_exists (cylD
    ((sampleD ((FnV.fixed v).call j.lo)).join (sampleD j.hi)) (Num.const _))
  apply Card.value
  apply a.map t
  · rintro _ _ ⟨i,w,s,⟨x,rfl,_⟩,rfl⟩ ⟨j,y,q,⟨z,rfl,_⟩,rfl⟩ e
    simp only [h,lo_cp,hi_cp] at e
    have k := agree_parts (agreeCyl (by rw [e]; exact own _ _ :
      InCyl (join (sample (g j)) (sample (Cyl z n)))
        (Cyl (join (sample (g i)) (sample (Cyl x n))) (ev n))))
    have ix := u.1 _ _ s q (((level_iff _ _).mp (u.has s)).trans
      ((cyl_eq k.1).trans ((level_iff _ _).mp (u.has q)).symm))
    have wx := ((level_iff n _).mp (show Level n (Cyl x n) from ⟨_,rfl⟩)).trans
      ((cyl_eq k.2).trans ((level_iff n _).mp (show Level n (Cyl z n) from ⟨_,rfl⟩)).symm)
    rw [ix,wx]
  intro w
  constructor
  · rintro ⟨z,rfl,p⟩
    obtain ⟨x,y,rfl⟩ := split_exists z
    obtain ⟨i,hi,e⟩ := (u.2 (Cyl x n)).mp ⟨_,rfl⟩
    have a := agreeCyl (sample_mem (Cyl x n))
    refine ⟨cp i (Cyl y n),⟨_,_,hi,⟨y,rfl,?_⟩,rfl⟩,?_⟩
    · rw [e]
      exact l _ _ (join_agree a (fun _ _ => rfl)) p
    simp only [h,lo_cp,hi_cp,e]
    exact (cyl_eq (join_agree a (agreeCyl (sample_mem _)))).symm
  rintro ⟨_,⟨i,y,_,⟨x,rfl,p⟩,rfl⟩,rfl⟩
  simp only [h,lo_cp,hi_cp]
  exact ⟨_,rfl,fiberL l _ x _ (agreeCyl (sample_mem _)) p⟩

theorem stretched (v : Inside g) (k : N M) : Inside (fun i => stretch (g i) k) :=
  graph_exists (stretchD ((FnV.fixed v).call (Num.norm (V.root _))) (Num.const _))

theorem scaled_sigma (v : Inside g) (n k : N M) :
    sigma n (fun i => stretch (g i) k) = stretch (sigma n g) k := by
  have w := stretched v k
  apply D.ind (r:=fun n => sigma n (fun i => stretch (g i) k) = stretch (sigma n g) k) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (sigmaD t (FnV.fixed w)).eq (stretchD (sigmaD t (FnV.fixed v)) (Num.const _))
  · rw [sigma0 w,sigma0 v,zero_stretch]
  intro a u
  rw [sigmaS w,sigmaS v,u,stretch_add]

theorem sections_stretch_le (d : Region M P) (l : Local (ev n) P)
    (f : Region M Q) (t : Local (ev n) Q)
    (h : ∀ x, size (fun y => P (join x y)) n ≤ stretch (size (fun y => Q (join x y)) n) k) :
    size P (ev n) ≤ stretch (size Q (ev n)) k := by
  obtain ⟨u,e⟩ := level_count n
  have v := fnVal M u
  rw [split_sum d l v e,split_sum f t v e,← scaled_sigma (fsIn f _ v)]
  exact sigma_mono (fsIn d _ v) (stretched (fsIn f _ v) _) (fun i _ => h _)

theorem sections_le (d : Region M P) (l : Local (ev n) P)
    (f : Region M Q) (t : Local (ev n) Q)
    (h : ∀ x, size (fun y => P (join x y)) n ≤ size (fun y => Q (join x y)) n) :
    size P (ev n) ≤ size Q (ev n) := by
  obtain ⟨u,e⟩ := level_count n
  have v := fnVal M u
  rw [split_sum d l v e,split_sum f t v e]
  exact sigma_mono (fsIn d _ v) (fsIn f _ v) (fun i _ => h _)


open RR.Internal.Listing.Lottery.Shift (coins_at power_left)
variable {A B : Real M → Prop} {t : N M} {x : Real M}

/-- For a fixed depth the three terms are unnormalized integer counts.
The dyadic denominator includes the selected word length k. -/
theorem row_sum (p : Region M P) (l : Local (ev n) P)
    (a : Region M A) (la : Local n A) (e : Region M B) (le : Local n B)
    (h : ∀ x, stretch (size (fiber P x) n) k ≤
      plus (stretch (ind A x) n) (stretch (stretch (ind B x) b) n)) :
    stretch (size P (ev n)) k ≤
      plus (stretch (size A n) n) (stretch (stretch (size B n) b) n) := by
  obtain ⟨c,z⟩ := coins_at n
  have u := c.full
  rw [z] at u
  have v := look_in c.list
  have a0 := measured_in c (indM a)
  have b0 := measured_in c (indM e)
  have a1 : sigma (pow n) (fun i => ind A (point c i)) = size A n :=
    (ind_mass c a (by rwa [z])).trans (by rw [z])
  have b1 : sigma (pow n) (fun i => ind B (point c i)) = size B n :=
    (ind_mass c e (by rwa [z])).trans (by rw [z])
  rw [split_sum p l v u,← scaled_sigma (fsIn p n v),← a1,← b1,
    ← scaled_sigma a0,← scaled_sigma b0,← scaled_sigma (stretched b0 _),
    ← sigma_add (stretched a0 _) (stretched (stretched b0 _) _)]
  apply sigma_mono (stretched (fsIn p n v) _)
  · exact graph_exists (((FnV.fixed (stretched a0 n)).call (Num.norm (V.root M))).add
      ((FnV.fixed (stretched (stretched b0 b) n)).call (Num.norm (V.root M))))
  exact fun i _ => h (point c i)

theorem block_size (x : Real M) (q : m ≤ n) :
    stretch (amt universeSet x m n) m = pow n := by
  obtain ⟨l,rfl⟩ := apart q
  rw [amt,size_scale (blockR (univR M) _ _) (blockL (univL m) x (refl _))]
  change stretch (stretch (amt universeSet x m m) l) m = _
  rw [block_one,← stretch_assoc,comm]; rfl

theorem size_false (h : ∀ x, ¬P x) (n : N M) : size P n = 0 :=
  (Card.zero fun _ ⟨x,_,p⟩ => h x p).value

theorem charge_rows {w : N M} (p : Region M P) (l : Local (ev n) P)
    (a : Region M A) (la : Local n A) (e : Region M B) (le : Local n B)
    (sub : ∀ x y, P (join x y) → A x)
    (global : ∀ x, stretch (size (fiber P x) n) k ≤ pow n)
    (good : ∀ x, ¬B x → stretch (size (fiber P x) n) (plus k b) ≤ pow n)
    (asize : stretch (size A n) m ≤ pow n)
    (bsize : stretch (size B n) (plus (plus b m) w) ≤ stretch t n) :
    stretch (size P (ev n)) (plus (plus (plus k b) m) w) ≤ stretch (plus (pow w) t) (ev n) := by
  have q := row_sum (k:=plus k b) (b:=b) p l a la e le (by
    intro x
    by_cases v : B x
    · rw [show ind B x = 1 from ite_eq_left v,stretch_assoc,stretch_swap 1]
      exact ll (stretch_mono _ (global x)) (leQ _ _)
    by_cases u : A x
    · rw [show ind A x = 1 from ite_eq_left u]
      exact ll (good x v) (leP _ _)
    rw [size_false (P:=fiber P x) (fun y r => u (sub x y r)),zero_stretch]
    exact zle _)
  rw [stretch_assoc,stretch_assoc]
  apply ll (stretch_mono w (stretch_mono m q))
  rw [stretch_add,stretch_add,stretch_swap _ n,stretch_swap (stretch (size B n) b) n,
    ← stretch_assoc _ b,stretch_swap _ n w,stretch_swap _ n w,← stretch_assoc (size B n),
    stretch_add (pow w) t,ev,stretch_assoc (pow w) n,stretch_assoc t n,scaled_pow w n]
  exact sum_mono (stretch_mono _ (stretch_mono _ asize)) (stretch_mono _ bsize)


structure Shrinking (D : N M → Real M → Prop) : Prop where
  defn : ChoiceDef M D
  loc : ∀ n, Local n (D n)
  dec : ∀ m n, m ≤ n → ∀ x, D n x → D m x

variable {D : N M → Real M → Prop} {U : Real M}

theorem Shrinking.reg (h : Shrinking D) (n : N M) : Region M (D n) :=
  fun r => h.defn (Num.const _) r

def Heavy (D : N M → Real M → Prop) (k n : N M) (x : Real M) :=
  ¬stretch (size (fiber (D n) x) n) k ≤ pow n

theorem Shrinking.heavy (d : Shrinking D) (k : N M) : Shrinking (Heavy D k) := by
  constructor
  · intro Γ A i x a v
    have e : Num A (fun t => size (fiber (D (i t)) (x t)) (i t)) := by
      apply countD (P:=fun t => slice (fiber (D (i t)) (x t)) (i t))
      apply IU823FO.D.exR
      let w := (Num.norm (V.last A)).up
      let y := RV.view (V.last A.up)
      exact (w.eq (cylD y a.up.up)).and (d.defn a.up.up (v.up.up.join y))
    exact ((stretchD e (Num.const _)).le (stretchD (Num.const 1) a)).neg
  · intro n x y e h u
    apply h
    apply ll _ u
    apply stretch_mono
    apply size_mono (fiberR (d.reg n) x) (fiberR (d.reg n) y)
    exact fun _ => d.loc n _ _ ((join_agree e (fun _ _ => rfl)).mono (leP _ _))
  intro m n l x h u
  apply h
  have f := size_mono (fiberR (d.reg n) x) (fiberR (d.reg m) x) n
    (fun y => d.dec _ _ l _)
  apply ll (stretch_mono _ f)
  obtain ⟨t,rfl⟩ := apart l
  rw [size_scale (fiberR (d.reg m) x) (fiberL ((d.loc m).upward (leP _ _)) x)]
  exact scale_le u _

theorem Shrinking.row (d : Shrinking D) (x : Real M) :
    Shrinking (fun n => fiber (D n) x) :=
  ⟨fun i u => d.defn i ((RV.const _).join u),fun n => fiberL ((d.loc n).upward (leP _ _)) x,
    fun _ _ l _ => d.dec _ _ l _⟩

theorem uniform (d : Shrinking D)
    (h : ∀ x, ¬OpenAt U k x → ∃ n, ¬D n x) :
    ∃ n, ∀ x, D n x → stage U k n x := by
  let P := fun n x => D n x → stage U k n x
  have a : ChoiceDef M P := fun i x =>
    (d.defn i x).imp (stageD (RV.const _) (Num.const _) i x)
  have l (n) : Local n (P n) := fun x y e u v =>
    stageL _ _ _ _ _ e (u (d.loc n y x (fun i g => (e i g).symm) v))
  have up : ∀ m n, m ≤ n → ∀ x, P m x → P n x := fun _ _ e _ v r =>
    stage_mono e _ (v (d.dec _ _ e _ r))
  apply bounded_stage a l up
  intro x
  by_cases g : OpenAt U k x
  · obtain ⟨n,t⟩ := (covered _ _ _).mp g
    exact ⟨n,fun _ => t⟩
  obtain ⟨n,t⟩ := h x g
  exact ⟨n,fun v => (t v).elim⟩

theorem small_of_thin (d : Shrinking D)
    (h : Thin (fun x => ∀ n, D n x) k) :
    ∃ n, stretch (size (D n) n) k ≤ pow n := by
  obtain ⟨U,b,p⟩ := h
  obtain ⟨n,v⟩ := uniform (U:=U) (k:=k) d
    (fun x u => not_forall.mp (fun e => u (p x e)))
  exact ⟨n,ll (stretch_mono _ (size_mono (d.reg _) (stageR _ _ _) n v))
    ((bound_iff _ _).mp b n)⟩

theorem conditional_null (d : Shrinking D) (x : Real M)
    (h : ∀ b, Thin (fun y => ∀ n, D n (join x y)) b) (k b : N M) :
    ∃ n, ¬Heavy D (plus k b) n x := by
  obtain ⟨n,v⟩ := small_of_thin (d.row x) (h (plus k b))
  exact ⟨n,fun u => u v⟩


def BudgetOn (U a : Real M) (m b t : N M) :=
  ∀ n, m ≤ n → stretch (amt (stage U 0 n) a m n) (plus b m) ≤ stretch t n

theorem budget_of_cut (h : ¬Cut true U b x m) : BudgetOn U x m b 1 := by
  intro n l
  have e := partition l (leftR U n) (leftL U n) x
  have w := arithmetic e (b:=b) (fun v => h ⟨n,zle _,l,v⟩)
  have r : (fun y => ¬leftIn U n y) = stage U 0 n :=
    funext fun _ => propext not_not
  rw [r] at w
  rw [stretch_assoc]
  exact ll (stretch_mono m w) (.inl (block_size x l))

theorem small_of_core (d : Shrinking D) (u : BudgetOn U x m b t)
    (a : N M) (sub : ∀ n, a ≤ n → ∀ y, D n y → Agree x y m)
    (h : ∀ y, ¬OpenAt U 0 y → ∃ n, ¬D n y) :
    ∃ n, a ≤ n ∧ stretch (size (D n) n) (plus b m) ≤ stretch t n := by
  obtain ⟨l,v⟩ := uniform d h
  let n := plus (plus m a) l
  have s : a ≤ n := ll (leQ _ _) (leP _ _)
  have e : m ≤ n := ll (leP _ _) (leP _ _)
  refine ⟨n,s,ll ?_ (u _ e)⟩
  apply stretch_mono
  apply size_mono (d.reg _) (blockR (stageR _ _ _) _ _)
  exact fun y r => ⟨sub _ s y r,stage_mono (leQ _ _) _ (v _ (d.dec _ _ (leQ _ _) y r))⟩

/-- A blank, or any single length-k word, costs at most one after
normalizing by 2^k. No density argument uses a bound depending on k. -/
theorem word_price (d : Region M P) (v : k ≤ n)
    (sub : ∀ u, P u → Agree x u k) :
    stretch (size P n) k ≤ pow n := by
  apply ll _ (.inl (block_size x v))
  apply stretch_mono
  exact size_mono d (blockR (univR M) x k) n (fun u h => ⟨sub u h,trivial⟩)

theorem selector_price (d : Region M P) (q : N M) (v : lo q ≤ n)
    (sub : ∀ u, P u → FirstJump.PackedInternal.selected q x u) :
    stretch (size P n) (lo q) ≤ pow n :=
  word_price d v (fun u h => ((FirstJump.PackedInternal.selected_iff q x u).mp (sub u h)).2)


def rectangle (x y : Real M) (m c : N M) (z : Real M) :=
  ∃ a s, z = join a s ∧ Agree x a m ∧ Agree y s c

variable {y : Real M} {c w : N M}

theorem rectR (x y : Real M) (m c : N M) : Region M (rectangle x y m c) := by
  intro Γ A z a
  apply IU823FO.D.exR
  apply IU823FO.D.exR
  let r := (RV.view (V.last A)).up
  let s := RV.view (V.last A.up)
  exact (Representation.eqD a.up.up (r.join s)).and
    ((agreeD (RV.const _) r (Num.const _)).and (agreeD (RV.const _) s (Num.const _)))

theorem rectL (x y : Real M) (l : m ≤ n) (v : c ≤ n) :
    Local (ev n) (rectangle x y m c) := by
  rintro _ z h ⟨a,s,rfl,j,k⟩
  obtain ⟨u,w,rfl⟩ := split_exists z
  obtain ⟨p,q⟩ := agree_parts h
  exact ⟨_,_,rfl,fun i t => (j i t).trans (p i (tll t l)),
    fun i t => (k i t).trans (q i (tll t v))⟩

theorem rect_size (x y : Real M) (l : m ≤ n) (v : c ≤ n) :
    stretch (size (rectangle x y m c) (ev n)) (plus c m) ≤ pow (ev n) := by
  have a : Region M (onBlock universeSet x m) := blockR (univR M) x m
  have q := blockL (univL n) x l
  have e : Region M (fun _ => False) := fun _ => IU823FO.D.no _
  have t : Local (M:=M) n (fun _ => False) := fun _ _ _ h => h
  have u := row_sum (k:=c) (b:=0) (rectR x y m c) (rectL x y l v) a q e t (by
    intro r
    have sub (s) (z : fiber (rectangle x y m c) r s) : Agree x r m ∧ Agree y s c := by
      obtain ⟨a,b,g,k⟩ := z
      obtain ⟨rfl,rfl⟩ := join_inj g
      exact k
    by_cases h : Agree x r m
    · rw [show ind (onBlock universeSet x m) r = 1 from ite_eq_left ⟨h,trivial⟩]
      exact ll (word_price (fiberR (rectR x y m c) r) v (fun s z => (sub s z).2)) (leP _ _)
    rw [size_false (P:=fiber (rectangle x y m c) r) (fun s z => h (sub s z).1),zero_stretch]
    exact zle _)
  rw [size_false (fun _ h => h),zero_stretch,zero_stretch,p0] at u
  rw [stretch_assoc]
  exact ll (stretch_mono _ u) (.inl ((power_left m _).symm.trans (block_total x l)))


theorem Heavy.witness (h : Heavy D k n x) : ∃ y, D n (join x y) := by
  apply Classical.byContradiction; intro v
  apply h
  rw [size_false (P:=fiber (D n) x) (fun y p => v ⟨y,p⟩),zero_stretch]
  exact zle _

theorem Heavy.bound (h : ¬Heavy D k n x) : stretch (size (fiber (D n) x) n) k ≤ pow n :=
  not_not.mp h

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩

/-- A decreasing clopen approximation to the error. The bad inner
code may depend on R, with no assumption of a uniform choice of codes.
Use b=6 and w=3 for (1+8+1)/512. -/
theorem nested_bound (d : Shrinking D)
    (outer : ¬Cut true U (plus b w) x m)
    (a : N M) (ma : m ≤ a) (ca : c ≤ a) (ka : k ≤ a)
    (sub : ∀ n, a ≤ n → ∀ r s u, D n (join (join r s) u) → Agree x r m ∧ Agree y s c)
    (sel : ∀ r, ∃ z, ∀ n, a ≤ n → ∀ s u, D n (join (join r s) u) → Agree z u k)
    (inner : ∀ r, ¬OpenAt U 0 r → ∃ V, ¬Cut true V b y c ∧
      ∀ s, ¬OpenAt V 0 s → ∀ h, Thin (fun u => ∀ n, D n (join (join r s) u)) h) :
    ∃ n, a ≤ n ∧ stretch (size (D n) n) (plus (plus (plus k m) c) (plus b w)) ≤
      stretch (plus 1 (plus (pow w) 1)) n := by
  let H := Heavy D (plus k (plus b w))
  let J := Heavy H (plus c b)
  have hd : Shrinking H := d.heavy _
  have jd : Shrinking J := hd.heavy _
  have hs (n) (l : a ≤ n) (r s) (h : H n (join r s)) : Agree x r m ∧ Agree y s c := by
    obtain ⟨u,t⟩ := Heavy.witness h
    exact sub n l r s u t
  have js (n) (l : a ≤ n) (r) (h : J n r) : Agree x r m := by
    obtain ⟨s,t⟩ := Heavy.witness h
    exact (hs _ l _ _ t).1
  have good (r) (h : ¬OpenAt U 0 r) : ∃ n, ¬J n r := by
    obtain ⟨V,g,f⟩ := inner r h
    obtain ⟨n,_,e⟩ := small_of_core (hd.row r) (budget_of_cut g) a
      (fun n l s v => (hs n l r s v).2)
      (fun s t => conditional_null d (join r s) (f s t) k (plus b w))
    rw [comm b c] at e
    exact ⟨n,fun v => v e⟩
  obtain ⟨n,l,u⟩ := small_of_core jd (budget_of_cut outer) a js good
  have p := ll ma l
  have q := ll ca l
  have hn : stretch (size (H n) (ev n)) (plus (plus (plus c b) m) w) ≤
      stretch (plus (pow w) 1) (ev n) := by
    apply charge_rows (hd.reg _) ((hd.loc n).upward (leP _ _))
      (blockR (univR M) x m) (blockL (univL n) x p) (jd.reg _) (jd.loc n)
      (fun r s t => ⟨(hs _ l r s t).1,trivial⟩)
      (fun r => word_price (fiberR (hd.reg _) _) q (fun s t => (hs _ l r s t).2))
      (fun _ t => Heavy.bound t) (.inl (block_size _ p))
    rwa [show plus (plus b m) w = plus (plus b w) m by ac_rfl]
  have n2 : n ≤ ev n := leP _ _
  have n4 : ev n ≤ ev (ev n) := leP _ _
  have v := ll l n2
  have he : stretch (size (H (ev n)) (ev n)) (plus (plus (plus b w) (plus c m)) 0) ≤
      stretch (plus (pow w) 1) (ev n) := by
    rw [p0,show plus (plus b w) (plus c m) = plus (plus (plus c b) m) w by ac_rfl]
    exact ll (stretch_mono _ (size_mono (hd.reg _) (hd.reg _) _ (hd.dec _ _ n2))) hn
  have sup (z u) (h : D (ev n) (join z u)) : rectangle x y m c z := by
    obtain ⟨r,s,rfl⟩ := split_exists z
    exact ⟨r,s,rfl,sub _ v r s u h⟩
  have pay (z) : stretch (size (fiber (D (ev n)) z) (ev n)) k ≤ pow (ev n) := by
    obtain ⟨r,s,rfl⟩ := split_exists z
    obtain ⟨w,t⟩ := sel r
    exact word_price (fiberR (d.reg _) _) (ll (ll ka l) n2) (t _ v s)
  have h := charge_rows (d.reg _) ((d.loc _).upward n4) (rectR x y m c) (rectL _ _ p q)
    (hd.reg _) (hd.loc _) sup pay (fun _ t => Heavy.bound t) (rect_size _ _ p q) he
  rw [p0,show plus (plus k (plus b w)) (plus c m) = plus (plus (plus k m) c) (plus b w)
    by ac_rfl,show pow (0 : N M) = 1 by rw [pow,stretch_zero]] at h
  refine ⟨_,ll v n4,ll ?_ h⟩
  exact stretch_mono _ (size_mono (d.reg _) (d.reg _) _ (d.dec _ _ n4))


open FirstJump.PackedInternal (packed selected selected_iff)
open FirstJump.SimulationInternal (nested)
open FirstJump.MassInternal (Above)

variable {E W f : Real M} {j L h e a q p : N M}

/-- Keep a fixed observed stage and remove the increasingly large
clopen approximation to the comparison event. -/
def gap (E W : Real M) (j L n : N M) (z : Real M) :=
  L ≤ n → stage E j L z ∧ ¬stage W j n z

theorem gap_shrinks (E W : Real M) (j L : N M) : Shrinking (gap E W j L) := by
  constructor
  · exact fun i x => ((Num.const L).le i).imp ((stageR _ _ _ x).and
      (stageD (RV.const _) (Num.const _) i x).neg)
  · exact fun n x y g h l => ⟨stageL _ _ _ x y (g.mono l) (h l).1,
      (stageL _ _ _).neg x y g (h l).2⟩
  exact fun m n l x h v => ⟨(h (ll v l)).1,fun w => (h (ll v l)).2 (stage_mono l x w)⟩

theorem gap_cost :
    size (stage E j L) n ≤ plus (charge W j n) (size (gap E W j L n) n) := by
  apply union_count (size_card (stageR _ _ _) _) (hit_count _ _ _)
    (size_card ((gap_shrinks _ _ _ _).reg _) _) (hit_pred _ _ _)
    (slice_local ((gap_shrinks _ _ _ _).reg _) _)
  rintro _ ⟨x,rfl,g⟩
  by_cases z : stage W j n x
  · exact .inl ⟨x,rfl,z⟩
  exact .inr ⟨x,rfl,fun _ => ⟨g,z⟩⟩

theorem above_of_gap {scale : Fn M}
    (obs : stretch (plus (stretch m b) (stretch t h)) L <
      stretch (charge E j L) (plus (plus h b) (scale j)))
    (u : L ≤ n)
    (v : stretch (size (gap E W j L n) n) (plus (scale j) b) ≤ stretch t n) :
    Above W scale j m h := by
  refine ⟨n,(split_lt _ _).resolve_right (fun l => ?_)⟩
  obtain ⟨s,rfl⟩ := apart u
  have cost := gap_cost (E:=E) (W:=W) (j:=j) (L:=L) (n:=plus L s)
  rw [size_scale (stageR _ _ _) (stageL _ _ _)] at cost
  change stretch (charge E j L) s ≤ _ at cost
  have z := stretch_lt s obs
  rw [stretch_swap (charge E j L),← stretch_assoc _ L,stretch_add,
    stretch_swap m b,stretch_swap t h] at z
  apply nlt _ (tll z (stretch_mono _ cost))
  rw [stretch_add,show plus (plus h b) (scale j) = plus (plus h (scale j)) b by ac_rfl,
    stretch_assoc (charge W _ _),show plus (plus h (scale j)) b = plus (plus (scale j) b) h
      by ac_rfl,stretch_assoc (size _ _)]
  exact sum_mono (stretch_mono _ l) (stretch_mono _ v)

/-- Uniform upper bound for the packed stage test. Any open comparison
cover of the selected target must have normalized charge greater than
m/2^h if the observation exceeds that number by (2+2^w)/2^(b+w). -/
theorem packed_bound {target : Real M → Real M → Real M → Prop}
    (eq : ∀ r t s u, OpenAt E (cp j q) (join (join (join r t) s) u) ↔
      packed f e a p c j q r t s u)
    (outer : ¬Cut true U (plus b w) (sample p) (lo p))
    (inner : ∀ R, ¬OpenAt U 0 R → ∃ V, ¬Cut true V b (sample c) (lo c) ∧
      ∀ s, ¬OpenAt V 0 s → ∀ d, Thin (fun u =>
        nested f e a j (join (join R s) u) ∧ ¬target R s u) d)
    (cover : ∀ r t s u, InCyl (join r t) p → InCyl s c → selected q r u →
      target (join r t) s u → OpenAt W (cp j q) (join (join (join r t) s) u))
    (obs : Above E (PackedInternal.exponent p c) (cp j q)
      (plus (stretch m (plus b w)) (stretch (plus 1 (plus (pow w) 1)) h)) (plus h (plus b w))) :
    Above W (PackedInternal.exponent p c) (cp j q) m h := by
  obtain ⟨L,g⟩ := obs
  let D := gap E W (cp j q) L
  let N := plus (plus L (lo p)) (plus (lo c) (lo q))
  have l : L ≤ N := ll (leP _ _) (leP _ _)
  have ma : lo p ≤ N := ll (leQ _ _) (leP _ _)
  have ca : lo c ≤ N := ll (leP _ _) (leQ _ _)
  have ka : lo q ≤ N := ll (leQ _ _) (leQ _ _)
  have get (n) (v : N ≤ n) (r t s u) (z : D n (join (join (join r t) s) u)) :=
    (eq r t s u).mp (stage_open _ (z (ll l v)).1)
  have sub (n) (v : N ≤ n) (R s u) (z : D n (join (join R s) u)) :
      Agree (sample p) R (lo p) ∧ Agree (sample c) s (lo c) := by
    obtain ⟨r,t,rfl⟩ := split_exists R
    have h := get _ v r t s u z
    exact ⟨(sample_mem _).same h.1,(sample_mem _).same h.2.1⟩
  have sel (R) : ∃ z, ∀ n, N ≤ n → ∀ s u, D n (join (join R s) u) → Agree z u (lo q) := by
    obtain ⟨r,t,rfl⟩ := split_exists R
    exact ⟨sample (hi (PackedInternal.read q r)),fun n v s u z =>
      ((selected_iff q r u).mp (get n v r t s u z).2.2.1).2⟩
  have small (R) (v : ¬OpenAt U 0 R) : ∃ V, ¬Cut true V b (sample c) (lo c) ∧
      ∀ s, ¬OpenAt V 0 s → ∀ d, Thin (fun u => ∀ n, D n (join (join R s) u)) d := by
    obtain ⟨r,t,rfl⟩ := split_exists R
    obtain ⟨V,d,z⟩ := inner _ v
    refine ⟨V,d,fun s o h => (z s o h).sub ?_⟩
    intro u all
    have y := get _ (.inl rfl) r t s u (all N)
    refine ⟨y.2.2.2,fun g => ?_⟩
    obtain ⟨n,hn⟩ := (covered _ _ _).mp (cover r t s u y.1 y.2.1 y.2.2.1 g)
    exact (all (plus L n) (leP _ _)).2 (stage_mono (leQ _ _) _ hn)
  obtain ⟨n,u,v⟩ := nested_bound (gap_shrinks _ _ _ _) outer N ma ca ka sub sel small
  apply above_of_gap g (ll l u)
  rw [PackedInternal.exponent,hi_cp]
  exact v


/-- The standard finite numerals inside the model. -/
def numeral (M : Model.{u}) : Nat → N M
  | 0 => 0
  | i+1 => S (numeral M i)

private theorem num_add (i j : Nat) :
    plus (numeral M i) (numeral M j) = numeral M (i + j) := by
  induction j with
  | zero => exact p0 _
  | succ j h =>
    exact (ps _ _).trans (congrArg S h)

private theorem num_mul (i j : Nat) :
    times (numeral M i) (numeral M j) = numeral M (i*j) := by
  induction i with
  | zero => rw [Nat.zero_mul,show numeral M 0 = 0 by rfl,times0]
  | succ i h => rw [Nat.succ_mul,show numeral M (i+1) = S (numeral M i) by rfl,timesS,h,num_add]

private theorem num_scale (i j : Nat) :
    stretch (numeral M i) (numeral M j) = numeral M (i * 2^j) := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.mul_one,show numeral M 0 = 0 by rfl,stretch_zero]
  | succ j h =>
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two,show numeral M (j+1) = S (numeral M j) by rfl,stretch_s,h,num_add]

private theorem num_lt {i j : Nat} (d : i < j) : numeral M i < numeral M j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [← num_add]
  exact tll (next _) (leP _ _)

/-- The dyadic cost used by packed_bound is strictly below 2/100. -/
theorem error_lt_two_percent (M : Model.{u}) :
    times (numeral M 100) (plus 1 (plus (pow (numeral M 3)) 1)) <
      stretch (plus 1 1) (plus (numeral M 6) (numeral M 3)) := by
  rw [pow,show (1 : N M) = numeral M 1 by rfl,num_scale,num_add,num_add,num_mul,
    num_add,num_add,num_scale]
  exact num_lt (by decide)

/-- Conditional failure strictly below 1/100 at every stage on a fixed
cylinder gives the inner cut bound used by packed_bound. -/
theorem cut_of_ninety_nine
    (ok : ∀ n, m ≤ n → times (numeral M 100) (amt (stage U 0 n) x m n) <
       amt universeSet x m n) : ¬Cut true U (numeral M 6) x m := by
  rintro ⟨n,_,l,h⟩
  have e := partition l (leftR U n) (leftL U n) x
  have eq : (fun y => ¬leftIn U n y) = stage U 0 n := funext fun _ => propext not_not
  rw [eq] at e
  change plus (stretch (amt (leftIn U n) x m n) (numeral M 6)) (amt universeSet x m n) ≤
      stretch (amt universeSet x m n) (numeral M 6) at h
  rw [e,stretch_add] at h
  have z := drop_add h
  rw [← e,← power_left] at z
  have eq100 : numeral M 100 = plus (pow (numeral M 6)) (numeral M 36) := by
    rw [pow,show (1 : N M) = numeral M 1 by rfl,num_scale,num_add]
  have g := ok n l
  rw [eq100,add_times] at g
  exact nlt (ll z (leP _ _)) g


/-- Null differences preserve every strict dyadic comparison, including
the normalization by the size of the conditioning cylinder. -/
theorem above_of_thin {scale : Fn M}
    (thin : ∀ d, Thin (fun u => OpenAt E j u ∧ ¬OpenAt W j u) d)
    (obs : Above E scale j m h) : Above W scale j m h := by
  obtain ⟨L,g⟩ := obs
  let b := S (plus h L)
  have a : plus (stretch m L) 1 ≤ stretch (charge E j L) (plus h (scale j)) := by
    change plus _ (S 0) ≤ _
    rw [ps,p0]
    exact Sle.mpr g
  have z : stretch 1 (plus h L) < stretch (1 : N M) b := by
    have t := strictR (pow (plus h L)) (pow_pos (plus h L))
    rw [p0] at t
    rw [show b = S (plus h L) by rfl,stretch_s]
    exact t
  have v : stretch (plus (stretch m b) (stretch 1 h)) L <
      stretch (charge E j L) (plus (plus h b) (scale j)) := by
    rw [stretch_add,stretch_swap m b,← stretch_assoc 1]
    apply tll (strictR _ z)
    rw [← stretch_add]
    apply ll (stretch_mono _ a)
    rw [← stretch_assoc,show plus (plus h (scale j)) b = plus (plus h b) (scale j) by ac_rfl]
    exact refl _
  obtain ⟨B,d,t⟩ := thin (plus (scale j) b)
  have shr := gap_shrinks E W j L
  obtain ⟨n,s⟩ := uniform (U:=B) (k:=plus (scale j) b) shr (by
    intro u w
    apply not_forall.mp
    intro r
    apply w
    refine t u ⟨stage_open _ (r L (refl _)).1,fun o => ?_⟩
    obtain ⟨k,e⟩ := (covered _ _ _).mp o
    exact (r (plus L k) (leP _ _)).2 (stage_mono (leQ _ _) _ e))
  apply above_of_gap v (leP L n)
  apply ll _ ((bound_iff _ _).mp d (plus L n))
  apply stretch_mono
  exact size_mono (shr.reg _) (stageR _ _ _) _ (fun u e =>
    stage_mono (leQ _ _) _ (s u (shr.dec _ _ (leQ _ _) u e)))

/-- Comparison of two tests after conditioning both on the same word. -/
theorem cylinder_compare {V : Real M}
    (left : ∀ u, OpenAt E j u ↔ InCyl u p ∧ OpenAt U j u)
    (right : ∀ u, OpenAt W j u ↔ InCyl u p ∧ OpenAt V j u)
    (null : ∀ d, Thin (fun u => OpenAt U j u ∧ ¬OpenAt V j u) d)
    (obs : Above E (fun _ => lo p) j m h) : Above W (fun _ => lo p) j m h := by
  apply above_of_thin _ obs
  intro d
  apply (null d).sub
  rintro u ⟨a,b⟩
  obtain ⟨c,e⟩ := (left u).mp a
  exact ⟨e,fun g => b ((right u).mpr ⟨c,g⟩)⟩

end FirstJump.BoundInternal
