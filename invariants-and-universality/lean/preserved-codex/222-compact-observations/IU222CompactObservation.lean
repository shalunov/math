import IU222ConditionalDigits

/-! Simultaneously coded relative clopen observation-prefix tests on an
internal conull bank of actual closed pieces. The two rails are a recoding
of the same forward observation, not a choice from its inverse fibers. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

def Rail (y r : Real M) :=
  ∀ i b, bit r (cp i b) = 1 ↔ bit y i = b

theorem railD {Γ : Type u} {A : Ctx M Γ} {y r : Γ → Real M}
    (a : RV A y) (c : RV A r) : D A (fun p => Rail (y p) (r p)) := by
  unfold Rail
  apply D.allN; apply D.allN
  let i := Num.norm (V.last A)
  let b := Num.norm (V.last A.up)
  exact ((bitD c.up.up (i.up.cp b)).eq (Num.const 1)).iff ((bitD a.up.up i.up).eq b)

theorem rail_real (y : Real M) : ∃ r, Rail y r := by
  let f := fun j : N M => if bit y (lo j) = hi j then (1 : N M) else 0
  have g : Inside f := by
    let j := Num.norm (V.root M)
    exact graph_exists (Num.cond ((bitD (RV.const y) j.lo).eq j.hi) (Num.const 1) (Num.const 0))
  refine ⟨tape f,fun i b => ?_⟩
  rw [g.bit_tape]
  unfold f
  simp only [lo_cp,hi_cp]
  by_cases e : bit y i = b
  · simp [e]
  · rw [ite_eq_right e,b0]
    exact iff_of_false (Ne.symm nz) e

theorem rail_graph (G : M.obj) :
    ∃ R : M.obj, ∀ x r : Real M, Rel R x r ↔ ∃ y : Real M, Rel G x y ∧ Rail y r := by
  let T (z : M.obj) := ∃ x r y : Real M, z = M.ordered x.v r.v ∧ Rel G x y ∧ Rail y r
  have d : D (base M) T := by
    apply D.exR; apply D.exR; apply D.exR
    let x := RV.view (V.last (base M))
    let r := RV.view (V.last (base M).up)
    let y := RV.view (V.last (base M).up.up)
    exact ((V.root M).up.up.up.eq (x.up.up.v.ord r.up.v)).and
      ((relD (V.const G) x.up.up y).and (railD y r.up))
  obtain ⟨R,h⟩ := sep (M.power (M.power (M.power M.omega))) d
  refine ⟨R,fun x r => ?_⟩
  rw [Rel,h]
  constructor
  · rintro ⟨_,a,b,y,e,t,l⟩
    obtain ⟨ha,hb⟩ := op_inj (M:=M) e
    exact ⟨y,by rwa [Real.ext ha],by rwa [Real.ext hb]⟩
  · rintro ⟨y,t,l⟩
    exact ⟨pair_bound ((M.power_spec _ _).mpr x.sub)
      ((M.power_spec _ _).mpr r.sub),x,r,y,rfl,t,l⟩

def SingleValued (G : M.obj) :=
  ∀ x a b : Real M, Rel G x a → Rel G x b → a = b

def PieceBank (G W C : M.obj) :=
  ∀ j (x y : Real M), ¬OpenAt (entry M W j) 0 x → Rel G x y →
    ∀ i b, OpenAt (entry M C j) (cp i b) x ↔ bit y i = b

theorem conull_rail_bank (ad : AD M) (G : M.obj) (tot : Total M G) (uniq : SingleValued G) :
    ∃ W C : M.obj, ∃ E : Real M, Small E ∧
      (∀ x, ¬AllOpen E x → ∃ j, ¬OpenAt (entry M W j) 0 x) ∧
      PieceBank G W C := by
  obtain ⟨R,bind⟩ := rail_graph G
  have totR : Total M R := by
    intro x
    obtain ⟨y,hy⟩ := tot x
    obtain ⟨r,hr⟩ := rail_real y
    exact ⟨r,(bind _ _).mpr ⟨y,hy,hr⟩⟩
  obtain ⟨W,w⟩ := best_pieces ad R
  obtain ⟨E,e,rv⟩ := conull_bank ad (thin_residual ad totR w)
  obtain ⟨C,c⟩ := choose_bits ad (fun i => (w i).1)
  refine ⟨W,C,E,e,?_,?_⟩
  · intro x hx
    apply not_forall.mp
    exact fun h => hx (rv _ h)
  · intro j x y hx hy i b
    obtain ⟨r,hr,hbits⟩ := c j x hx
    obtain ⟨y',hy',rail⟩ := (bind x r).mp hr
    rw [← hbits,rail,uniq _ _ _ hy' hy]

def Below (F : N M → Real M → Prop) (n : N M) (x : Real M) :=
  ∀ i, i < n → F i x

theorem belowD {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}
    {F : N M → Real M → Prop} (d : ChoiceDef M F) (n : Num A i) (a : RV A x) :
    D A (fun p => Below F (i p) (x p)) := by
  apply D.allN
  let k := Num.norm (V.last A)
  exact (k.lt n.up).imp (d k a.up)

/-- Bounded intersections use the model's internal finite number of
    factors, not an ambient finite list. -/
theorem below_overt {F : N M → Real M → Prop} (d : ChoiceDef M F) (p : ∀ i, Overt (F i))
    (n : N M) : Overt (Below F n) := by
  apply D.ind (r:=fun n => Overt (Below F n)) _ _ _ n
  · let j := Num.norm (V.root M)
    apply allR
    let x := RV.view (V.last (base M))
    apply D.imp (belowD d j.up x)
    apply D.exN; apply allR
    let b := Num.norm (V.last (base M).up)
    let y := RV.view (V.last (base M).up.up)
    exact (agreeD x.up.up y b.up).imp (belowD d j.up.up.up y)
  · exact fun _ _ => ⟨0,fun _ _ i hi => (lt0 i hi).elim⟩
  · intro k h x hx
    have a : Below F k x := fun i hi => hx i (trans hi (next k))
    obtain ⟨n,u⟩ := h x a
    obtain ⟨m,v⟩ := p k x (hx k (next k))
    refine ⟨plus n m,fun y e i hi => ?_⟩
    rcases ltS.mp hi with rfl|l
    · exact v y (e.mono (leQ _ _))
    · exact u y (e.mono (leP _ _)) i l

def PositivePrefix (C : Real M) (o : Real M) (m : N M) :=
  Below (fun i x => OpenAt C (cp i (bit o i)) x) m

def NegativePrefix (C : Real M) (o : Real M) (m : N M) (x : Real M) :=
  ∃ i, i < m ∧ ∃ b, bit o i ≠ b ∧ OpenAt C (cp i b) x

theorem negativePrefixD {Γ : Type u} {A : Ctx M Γ}
    {c o x : Γ → Real M} {m : Γ → N M} (a : RV A c) (b : RV A o)
    (n : Num A m) (z : RV A x) : D A (fun g => NegativePrefix (c g) (o g) (m g) (x g)) := by
  unfold NegativePrefix
  apply D.exN
  let i := Num.norm (V.last A)
  apply D.and (i.lt n.up)
  apply D.exN
  let v := Num.norm (V.last A.up)
  exact ((bitD b.up.up i.up).eq v).neg.and (openD a.up.up (i.up.cp v) z.up.up)

theorem negativePrefix_overt (C o : Real M) (m : N M) : Overt (NegativePrefix C o m) := by
  rintro x ⟨i,hi,b,hn,ho⟩
  obtain ⟨n,h⟩ := openO C (cp i b) x ho
  exact ⟨n,fun y e => ⟨i,hi,b,hn,h y e⟩⟩

/-- One pair of internal open banks for all piece/prefix-length indices.
    On the closed piece the positive row is exactly the observation test,
    and the negative row is exactly its complement. The full compact cell
    is the complement of the open negative row including the outside. -/
theorem compact_observation_codes {G W C : M.obj} (tot : Total M G) (p : PieceBank G W C)
    (o : Real M) : ∃ U V : Real M, ∀ j m x,
      (¬OpenAt (entry M W j) 0 x → (OpenAt U (cp j m) x ↔ Observed G o m x)) ∧
      (¬OpenAt V (cp j m) x ↔ ¬OpenAt (entry M W j) 0 x ∧ Observed G o m x) := by
  let P := fun k x => PositivePrefix (entry M C (lo k)) o (hi k) x
  let Q := fun k x => OpenAt (entry M W (lo k)) 0 x ∨
    NegativePrefix (entry M C (lo k)) o (hi k) x
  have pd : ChoiceDef M P := by
    intro Γ A k x v z
    apply D.allN
    let i := Num.norm (V.last A)
    exact (i.lt v.hi.up).imp (openD (entryD (V.const C) v.lo.up)
      (i.cp (bitD (RV.const o) i)) z.up)
  have qd : ChoiceDef M Q := fun k z =>
    (openD (entryD (V.const W) k.lo) (Num.const 0) z).or
      (negativePrefixD (entryD (V.const C) k.lo) (RV.const o) k.hi z)
  obtain ⟨U,u⟩ := open_code pd (fun k => below_overt
    (F:=fun i x => OpenAt (entry M C (lo k)) (cp i (bit o i)) x)
    (fun i x => openD (RV.const _) (i.cp (bitD (RV.const o) i)) x)
    (fun i => openO _ _) _)
  obtain ⟨V,v⟩ := open_code qd (fun _ => (openO _ _).either (negativePrefix_overt _ _ _))
  refine ⟨U,V,fun j m x => ?_⟩
  obtain ⟨y,hy⟩ := tot x
  have eq (h : ¬OpenAt (entry M W j) 0 x) : Observed G o m x ↔ Agree y o m := by
    constructor
    · rintro ⟨z,hz,ag⟩ i hi
      exact ((p j x y h hy i (bit o i)).mp ((p j x z h hz i (bit o i)).mpr (ag i hi)))
    · exact fun ag => ⟨y,hy,ag⟩
  have up : OpenAt U (cp j m) x ↔ PositivePrefix (entry M C j) o m x := by
    rw [u]; simp only [P,lo_cp,hi_cp]
  have vp : OpenAt V (cp j m) x ↔
      OpenAt (entry M W j) 0 x ∨ NegativePrefix (entry M C j) o m x := by
    rw [v]; simp only [Q,lo_cp,hi_cp]
  constructor
  · intro core
    rw [up,eq core]
    exact ⟨fun a i h => (p j x y core hy i (bit o i)).mp (a i h),
      fun a i h => (p j x y core hy i (bit o i)).mpr (a i h)⟩
  · rw [vp]
    constructor
    · intro h
      have core : ¬OpenAt (entry M W j) 0 x := fun q => h (.inl q)
      refine ⟨core,(eq core).mpr (fun i hi => ?_)⟩
      apply byContradiction
      intro r
      exact h (.inr ⟨i,hi,bit y i,Ne.symm r,(p j x y core hy i (bit y i)).mpr rfl⟩)
    · rintro ⟨core,ho⟩ (r|⟨i,hi,b,hb,hc⟩)
      · exact core r
      · exact hb (((eq core).mp ho i hi).symm.trans ((p j x y core hy i b).mp hc))

theorem conull_compact_observation (ad : AD M) (G : M.obj) (tot : Total M G)
    (uniq : SingleValued G) :
    ∃ W C : M.obj, ∃ E : Real M, Small E ∧
      (∀ x, ¬AllOpen E x → ∃ j, ¬OpenAt (entry M W j) 0 x) ∧
      (∀ o, ∃ U V : Real M, ∀ j m x,
        (¬OpenAt (entry M W j) 0 x → (OpenAt U (cp j m) x ↔ Observed G o m x)) ∧
        (¬OpenAt V (cp j m) x ↔ ¬OpenAt (entry M W j) 0 x ∧ Observed G o m x)) ∧
      PieceBank G W C := by
  obtain ⟨W,C,E,e,h,p⟩ := conull_rail_bank ad G tot uniq
  exact ⟨W,C,E,e,h,compact_observation_codes tot p,p⟩

end IU222FO.DigitPredictor
