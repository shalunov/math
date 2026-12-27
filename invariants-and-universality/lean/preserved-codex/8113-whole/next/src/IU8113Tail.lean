import IU8113Regular

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


def shiftBy (m : N M) (x : Real M) := tape (fun i => bit x (plus m i))

theorem shiftD {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (m : N M)
    (e : RV A x) : RV A (fun a => shiftBy m (x a)) :=
  FnV.tape (t:=fun a i => bit (x a) (plus m i))
    (bitD e.up ((Num.const _).add (Num.norm (IU823FO.V.last _))))

theorem shiftBit (m : N M) (x : Real M) (i : N M) :
    bit (shiftBy m x) i = bit x (plus m i) := by
  have h : Inside (fun i => bit x (plus m i)) :=
    graph_exists (bitD (RV.const _) ((Num.const _).add (Num.norm (IU823FO.V.root M))))
  exact (h.bit_tape i).trans (bit_bool _ _)

theorem shift_degree (m : N M) (x : Real M) : degree (shiftBy m x) = degree x := by
  apply (degree_eq _ _).mpr
  constructor
  · apply ((Computes.self (bitIn x)).ap ((Computes.kon m).add Computes.ident)).cong
    exact fun i => (shiftBit m x i).symm
  let j := Computes.ident (o:=bit (shiftBy m x))
  apply (j.iflt (Computes.kon m) ((Computes.kon (tab m (bit x))).look j)
    ((Computes.self (bitIn (shiftBy m x))).ap (j.cut (Computes.kon m)))).cong
  intro i
  split
  next h => exact look_tab (bitIn x) h
  next h =>
    obtain ⟨t,rfl⟩ := apart ((split_lt _ _).resolve_left h)
    rw [shiftBit,cut_plus]

def spliceAt (m : N M) (x y : Real M) :=
  tape (fun i => if i<m then bit x i else bit y (cut i m))

theorem spliceD {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M} (m : N M)
    (e : RV A x) (g : RV A y) : RV A (fun a => spliceAt m (x a) (y a)) := by
  let i := Num.norm (IU823FO.V.last A)
  exact FnV.tape (t:=fun a i => if i<m then bit (x a) i else bit (y a) (cut i m))
    (Num.cond (i.lt (Num.const _)) (bitD e.up i) (bitD g.up (i.cut (Num.const _))))

theorem spliceSpec (m : N M) (x y : Real M) :
    Agree x (spliceAt m x y) m ∧ shiftBy m (spliceAt m x y) = y := by
  have h : Inside (fun i => if i<m then bit x i else bit y (cut i m)) :=
    graph_exists (by jl)
  constructor
  · intro i hi
    rw [spliceAt,h.bit_tape,ite_eq_left hi,bit_bool]
  apply Real.by_bit
  intro i
  rw [shiftBit,spliceAt,h.bit_tape,ite_eq_right (nlt (leP _ _)),cut_plus,bit_bool]

theorem shift_agree (m : N M) {n : N M} {x y : Real M} (e : Agree x y (plus m n)) :
    Agree (shiftBy m x) (shiftBy m y) n := by
  intro i t
  rw [shiftBit,shiftBit,e _ (strictR m t)]

theorem separated {U V : Real M} (m : N M)
    (h : ∀ x, ¬OpenAt U 0 x → OpenAt V 0 (shiftBy m x)) :
    ∃ n, ∀ x, ¬stage V 0 n (shiftBy m x) → stage U 0 (plus m n) x := by
  let p := fun w => ∀ x, InCyl x w → stage U 0 (lo w) x ∨ stage V 0 (lo w) (shiftBy m x)
  obtain ⟨Q,e⟩ := mark_set (fun _ => p) (by
    apply D.allR
    let a := (Num.norm (IU823FO.V.root M)).hi.up
    let x := RV.view (IU823FO.V.last (base M))
    exact (inCylD x a).imp ((stageD (RV.const _) (Num.const _) a.lo x).or
      (stageD (RV.const _) (Num.const _) a.lo (shiftD m x))))
  have full (x) : OpenAt Q 0 x := by
    by_cases g : OpenAt U 0 x
    · obtain ⟨n,v⟩ := (covered _ _ _).mp g
      refine ⟨_,(e _ _).mpr ?_,own x n⟩
      intro y r
      rw [Cyl,lo_tab]
      exact .inl (stageL _ _ _ _ _ (agreeCyl r) v)
    obtain ⟨n,v⟩ := (covered _ _ _).mp (h x g)
    refine ⟨_,(e _ _).mpr ?_,own x (plus m n)⟩
    intro y r
    rw [Cyl,lo_tab]
    exact .inr (stage_mono (leQ _ _) _ (stageL _ _ _ _ _ (shift_agree m (agreeCyl r)) v))
  let v := (Num.norm (IU823FO.V.root M)).hi
  obtain ⟨B,b⟩ := mark_set (M:=M) (fun _ w => w=w) (v.eq v)
  obtain ⟨n,t⟩ := finite_cover (U:=B) (V:=Q) (m:=0) (fun x _ => full x)
  refine ⟨n,fun x s => ?_⟩
  obtain ⟨w,l,z,a⟩ := t x ⟨Cyl x 0,by rw [Cyl,lo_tab]; exact refl _,(b _ _).mpr rfl,own _ _⟩
  exact stage_mono (ll l (leQ _ _)) _ (((e _ _).mp z x a).resolve_right
    (fun q => s (stage_mono l _ q)))

def SafePart (U : Real M) (m : N M) (x : Real M) := ¬stage U 0 m x
theorem safeR (U : Real M) (m : N M) : Region M (SafePart U m) :=
  fun v => (stageR U 0 m v).neg
theorem safeL (U : Real M) (m : N M) : Local m (SafePart U m) := (stageL U 0 m).neg

theorem safeSize {U : Real M} {k a : N M} (p : a < pow k) (c : Cap U k a) (m : N M) :
    pow m ≤ stretch (size (SafePart U m) m) k := by
  have eq : pow m = plus (charge U 0 m) (size (SafePart U m) m) := by
    have f : size (fun _ : Real M => True) m = pow m := by
      have z : slice (fun _ : Real M => True) m = Level m := by
        funext w
        exact propext ⟨fun ⟨x,h,_⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,h,trivial⟩⟩
      rw [size,z,(level_count m).value]
    rw [← f]
    exact size_add (stageR _ _ _) (safeR _ _) (stageL _ _ _) (fun _ y z => z y)
      (fun _ => iff_of_true trivial (Classical.em _))
  apply drop_add (a:=stretch a m)
  have r := stretch_mono m (Sle.mpr p)
  rw [show S a = plus a 1 from by rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add,
    scaled_pow,eq,stretch_add] at r
  exact ll r (monoL _ (c m))

theorem decode_level {w n : N M} (v : Level n w) : Cyl (unword w) n = w := by
  obtain ⟨x,rfl⟩ := v
  exact (cyl_eq (agreeCyl (unword_cyl _))).symm

theorem decode_slice {P : Real M → Prop} {n w : N M} (l : Local n P)
    (h : slice P n w) : P (unword w) := by
  obtain ⟨x,rfl,p⟩ := h
  exact l x _ (agreeCyl (unword_cyl _)) p

theorem agree_of_eq {x y : Real M} {n : N M} (e : Cyl x n = Cyl y n) : Agree x y n :=
  agreeCyl (by rw [e]; exact own _ _)

theorem slice_level {P : Real M → Prop} {n w : N M} : slice P n w → Level n w :=
  fun ⟨x,r,_⟩ => ⟨x,r⟩

theorem tailPacking {U V : Real M} {m n k : N M}
    (e : ∀ x, ¬stage V 0 n (shiftBy m x) → stage U 0 (plus m n) x)
    (h : pow n ≤ stretch (size (SafePart V n) n) k) :
    stretch (size (SafePart U m) m) n ≤ stretch (size (Tail U 0 m (plus m n)) (plus m n)) k := by
  obtain ⟨g,g1,g2⟩ := (embeds_iff (level_count n)
    (copy_count (slice_local (safeR V n) n) (size_card (safeR V n) n) k)).mpr h
  let f := fun i => cp (Cyl (spliceAt m (unword (lo i))
    (unword (lo (val M g (hi i))))) (plus m n)) (hi (val M g (hi i)))
  have t : Inside f := by
    let i := Num.norm (IU823FO.V.root M)
    let j := Num.val (IU823FO.V.const g) i.hi
    exact graph_exists ((cylD (spliceD m (unwordD i.lo) (unwordD j.lo)) (Num.const _)).cp j.hi)
  apply (copy_count (slice_local (safeR U m) m) (size_card (safeR U m) m) n).le
    (copy_count (slice_local (tailR U 0 m (plus m n)) _) (size_card (tailR _ _ _ _) _) k) t
  · rintro _ ⟨w,v,rfl,a,b⟩
    obtain ⟨y,z,d,p,q⟩ := g1 v b
    simp only [f,lo_cp,hi_cp,d]
    have s := spliceSpec m (unword w) (unword y)
    refine ⟨_,_,rfl,⟨_,rfl,e _ ?_,safeL _ _ _ _ s.1 (decode_slice (safeL _ _) a)⟩,q⟩
    rw [s.2]; exact decode_slice (safeL _ _) p
  rintro _ _ ⟨w,v,rfl,a,b⟩ ⟨w',v',rfl,a',b'⟩ eq
  obtain ⟨y,z,d,p,_⟩ := g1 v b
  obtain ⟨y',z',d',p',_⟩ := g1 v' b'
  simp only [f,lo_cp,hi_cp,d,d'] at eq
  obtain ⟨eq1,rfl⟩ := cp_inj eq
  have l := agree_of_eq eq1
  have l1 := l.mono (leP _ _)
  have l2 := shift_agree m l
  rw [(spliceSpec _ _ _).2,(spliceSpec _ _ _).2] at l2
  have y1 := cyl_eq l2
  rw [decode_level (show Level n y from slice_level p),
    decode_level (show Level n y' from slice_level p')] at y1
  have e1 : v=v' := g2 v v' b b' (by rw [d,d',y1])
  have q1 : Agree (unword w) (unword w') m := fun i u =>
    ((spliceSpec _ (unword w) (unword y)).1 i u).trans
      ((l1 i u).trans ((spliceSpec _ (unword w') (unword y')).1 i u).symm)
  have z1 := cyl_eq q1
  rw [decode_level (show Level m w from slice_level a),
    decode_level (show Level m w' from slice_level a')] at z1
  rw [z1,e1]

theorem positive_shift {U V : Real M} (u : PositiveClosed U) (v : PositiveClosed V) :
    ∃ m x, ¬OpenAt U 0 x ∧ ¬OpenAt V 0 (shiftBy m x) := by
  obtain ⟨k,a,p,c⟩ := u
  obtain ⟨j,b,q,d⟩ := v
  obtain ⟨m,r⟩ := near_stage U 0 (S (plus j k))
  apply byContradiction
  intro g
  obtain ⟨n,e⟩ := separated (U:=U) (V:=V) m
    (fun x h => not_not.mp fun t => g ⟨m,x,h,t⟩)
  have t := stretch_mono k (tailPacking e (safeSize q d n))
  have z := stretch_mono n (safeSize p c m)
  rw [stretch_swap _ k n] at z
  have f := ll z t
  rw [← stretch_assoc _ j k,show stretch (pow m) n = pow (plus m n) from (stretch_assoc 1 m n).symm] at f
  have y := near_tail r (leP m n)
  rw [stretch_s] at y
  apply nlt y
  have i := strictR (stretch (size (Tail U 0 m (plus m n)) (plus m n)) (plus j k))
    (tll (pow_pos _) f)
  rw [p0] at i
  exact llt f i

theorem degree_zero_one (ad : AD M) (B : M.obj) :
    Fair (fun r : Real M => M.mem (degree r) B) ∨
    Fair (fun r : Real M => ¬ M.mem (degree r) B) := by
  by_cases a : Fair (fun r : Real M => M.mem (degree r) B)
  · exact .inl a
  right
  apply byContradiction
  intro b
  obtain ⟨X,e⟩ := sep (IU882.C M) ((V.degree (RV.view (V.root M))).mem (V.const B))
  obtain ⟨Y,d⟩ := sep (IU882.C M) ((V.degree (RV.view (V.root M))).mem (V.const B)).neg
  have u (r : Real M) : M.mem r.v X ↔ M.mem (degree r) B := by
    rw [e,view_eq,and_iff_right ((IU882.C_spec _).mpr ⟨r,rfl⟩)]
  have v (r : Real M) : M.mem r.v Y ↔ ¬ M.mem (degree r) B := by
    rw [d,view_eq,and_iff_right ((IU882.C_spec _).mpr ⟨r,rfl⟩)]
  obtain ⟨U,p,h⟩ := compact_positive ad X (fun c => a (c.mono (fun r => (u r).mp)))
  obtain ⟨W,q,g⟩ := compact_positive ad Y (fun c => b (c.mono (fun r => (v r).mp)))
  obtain ⟨m,x,l,t⟩ := positive_shift p q
  apply t
  apply g
  rw [v,shift_degree]
  exact fun k => l (h _ ((u _).mpr k))

end IU8113
