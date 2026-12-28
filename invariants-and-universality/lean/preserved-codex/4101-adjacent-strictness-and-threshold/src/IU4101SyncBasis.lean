import IU4101ChartPresentation
set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Stabilize a whole word of signed tests using induction in the *outer*
   model. In particular its length need not be a standard natural number. -/
namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101ActualRelative IU222FO.ActualRelative
open IU4101Chart IU4101SignedBasis IU4101FiniteBasis IU4102.Native
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

private theorem stabilize_outer (s : Setting M)
    {X R x : M.obj} (hx : M.mem x s.P.X) (pos : ∃ p, p ∈ X)
    (legal : ∀ p y, p ∈ X → IU4102.val R p y → M.mem y s.P.X)
    (join : ∀ p q, p ∈ X → q ∈ X → ∃ t, t ∈ X ∧
      ∀ y, IU4102.val R t y → IU4102.val R p y ∧ IU4102.val R q y)
    (atoms : ∀ i, i ∈ s.P.a → ∀ k n m : N M, ∃ t, t ∈ X ∧
      ∀ y, IU4102.val R t y → (RawTest x i k.v n.v m.v ↔ RawTest y i k.v n.v m.v))
    (w : N M) :
    ∃ t, t ∈ X ∧ ∀ y, IU4102.val R t y → (IU4102.row s.R w.v x ↔ IU4102.row s.R w.v y) := by
  classical
  obtain ⟨p₀,pX⟩ := pos
  have old (j : N M) : ∃ p, p ∈ X ∧ ∀ y, IU4102.val R p y →
      (IU4102.row s.P.O j.v x ↔ IU4102.row s.P.O j.v y) := by
    by_cases hit : ∃ z, z ∈ s.P.X ∧ IU4102.row s.P.O j.v z
    · obtain ⟨z,zX,jz⟩ := hit
      rcases read_probe s (u := j) zX jz with wide|⟨_,k,n,m,r,⟨r',rr',cell⟩,rr,ra,_⟩
      · exact ⟨p₀,pX,fun y v => ⟨fun _ => wide y (legal p₀ y pX v), fun _ => wide x hx⟩⟩
      have e := key_obj s rr' rr
      subst r'
      obtain ⟨p,px,ag⟩ := atoms r ra k n m
      exact ⟨p,px,fun y v => (cell x hx).trans
        ((ag y v).trans (cell y (legal p y px v)).symm)⟩
    · exact ⟨p₀,pX,fun y v => ⟨fun h => (hit ⟨x,hx,h⟩).elim,
        fun h => (hit ⟨y,legal p₀ y pX v,h⟩).elim⟩⟩
  have sign (j : N M) : ∃ p, p ∈ X ∧ ∀ y, IU4102.val R p y →
      (IU4102.row s.signed j.v x ↔ IU4102.row s.signed j.v y) := by
    obtain ⟨p,px,stable⟩ := old (lo j)
    refine ⟨p,px,fun y v => ?_⟩
    rw [s.basis.signed_rows,s.basis.signed_rows,and_iff_right hx,
      and_iff_right (legal p y px v),signed,signed]
    split
    · exact stable y v
    · exact not_congr (stable y v)
  let C (n : N M) := ∃ p, p ∈ X ∧ ∀ y, IU4102.val R p y → ∀ i : N M, i < n →
    (IU4102.row s.signed (pred (look w i)).v x ↔ IU4102.row s.signed (pred (look w i)).v y)
  have all (n : N M) : C n := by
    apply D.ind (r := C) _ _ _ n
    · unfold C
      apply D.ex
      let p := V.last (base M)
      refine (p.mem (V.const X)).and ?_
      apply D.all
      let y := V.last (base M).up
      refine (val_d (V.const R) p.up y).imp ?_
      apply D.allN
      let i := Num.norm (V.last (base M).up.up)
      let j := ((Num.const w).look i).pred.v
      exact (i.lt (Num.norm (V.root M)).up.up.up).imp
        ((row_d (V.const s.signed) j (V.const x)).iff (row_d (V.const s.signed) j y.up))
    · exact ⟨p₀,pX,fun _ _ i hi => (lt0 i hi).elim⟩
    · rintro n ⟨p,px,prior⟩
      obtain ⟨q,qx,last⟩ := sign (pred (look w n))
      obtain ⟨t,tx,below⟩ := join p q px qx
      refine ⟨t,tx,fun y v i hi => ?_⟩
      rcases ltS.mp hi with rfl|h
      · exact last y (below y v).2
      · exact prior y (below y v).1 i h
  obtain ⟨t,tx,all'⟩ := all (lo w)
  refine ⟨t,tx,fun y v => ?_⟩
  rw [s.basis.rows,s.basis.rows,and_iff_right hx,and_iff_right (legal t y tx v)]
  exact forall_congr' fun i => imp_congr_right fun h =>
    imp_congr_right fun _ => all' y v i h

/-- Each actual basic cell stabilizes on a single condition of the
    specified filter, using only its directedness and raw test localities. -/
theorem stabilize_basis (s : Setting M) {p : Real M} {b c T A₀ L O : M.obj}
    (P : PresentationIn s p b c T A₀ L O)
    {X R x : (inner p).obj} (hx : x ∈ P.X) (pos : ∃ t, t ∈ X)
    (directed : ∀ t u, t ∈ X → u ∈ X → ∃ r, r ∈ X ∧ IU4102.sub t r ∧ IU4102.sub u r)
    (legal : ∀ t y, t ∈ X → IU4102.val R t y → y ∈ P.X)
    (down : ∀ t u y, t ∈ X → u ∈ X → IU4102.sub t u → IU4102.val R u y → IU4102.val R t y)
    (atoms : ∀ i k n m, i ∈ P.H.a → k ∈ (inner p).omega →
      n ∈ (inner p).omega → m ∈ (inner p).omega → ∃ t, t ∈ X ∧
        ∀ y, IU4102.val R t y → (RawTest x i k n m ↔ RawTest y i k n m)) :
    ∀ j, j ∈ (inner p).omega → ∃ t, t ∈ X ∧
      ∀ y, IU4102.val R t y → (IU4102.row P.B j x ↔ IU4102.row P.B j y) := by
  let J := inclusion p
  obtain ⟨t₀,tX⟩ := pos
  have legal' (t y : M.obj) (ht : t ∈ J.i X) (v : IU4102.val (J.i R) t y) :
      M.mem y s.P.X := by
    obtain ⟨q,hq,rfl⟩ := (J.initial.down X t).mp ht
    obtain ⟨z,qz,rfl⟩ := J.initial.value v
    exact P.input z (legal q z hq qz)
  have join (t u : M.obj) (ht : t ∈ J.i X) (hu : u ∈ J.i X) :
      ∃ r, r ∈ J.i X ∧ ∀ y, IU4102.val (J.i R) r y →
        IU4102.val (J.i R) t y ∧ IU4102.val (J.i R) u y := by
    obtain ⟨q,hq,rfl⟩ := (J.initial.down X t).mp ht
    obtain ⟨q',hq',rfl⟩ := (J.initial.down X u).mp hu
    obtain ⟨r,rx,qr,qr'⟩ := directed q q' hq hq'
    refine ⟨J.i r,(J.initial.mem r X).mpr rx,fun y ry => ?_⟩
    obtain ⟨z,rz,rfl⟩ := J.initial.value ry
    exact ⟨J.initial.valUp (down q r z hq rx qr rz),J.initial.valUp (down q' r z hq' rx qr' rz)⟩
  have old (i : M.obj) (ia : i ∈ s.P.a) (k n m : N M) :
      ∃ t, t ∈ J.i X ∧ ∀ y, IU4102.val (J.i R) t y →
        (RawTest (J.i x) i k.v n.v m.v ↔ RawTest y i k.v n.v m.v) := by
    obtain ⟨r,ra,rfl⟩ := (J.initial.down P.H.a i).mp (P.H.height.symm ▸ ia)
    obtain ⟨k',rfl⟩ := J.number_surj k
    obtain ⟨n',rfl⟩ := J.number_surj n
    obtain ⟨m',rfl⟩ := J.number_surj m
    obtain ⟨t,tx,h⟩ := atoms r k'.v n'.v m'.v ra k'.ok n'.ok m'.ok
    refine ⟨J.i t,(J.initial.mem _ _).mpr tx,fun y ty => ?_⟩
    obtain ⟨z,tz,rfl⟩ := J.initial.value ty
    exact (IU4101RawInitial.raw_test_abs J x r k'.v n'.v m'.v).trans
      ((h z tz).trans (IU4101RawInitial.raw_test_abs J z r k'.v n'.v m'.v).symm)
  intro j jw
  obtain ⟨t,tx,stable⟩ := stabilize_outer s (P.input x hx)
    ⟨J.i t₀,(J.initial.mem _ _).mpr tX⟩ legal' join old (J.number ⟨j,jw⟩)
  obtain ⟨u,ux,rfl⟩ := (J.initial.down X t).mp tx
  exact ⟨u,ux,fun y uy => (P.basis x hx j jw).symm.trans
    ((stable (J.i y) (J.initial.valUp uy)).trans (P.basis y (legal u y ux uy) j jw))⟩

end IU4101Sync
