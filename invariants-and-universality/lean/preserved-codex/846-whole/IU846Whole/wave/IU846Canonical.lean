import IU846DegreeSpace

/-! Non-vacuity of the data requirements over each model of ZF + AD.
Build both real codes, the Cantor and degree carriers, and the quotient
graph in that model, retaining its original zero, one, two and omega. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}

theorem doublingDigits (z : d.ZF) (a : M) (na : d.N a) :
    ∃ v, d.num v ∧ ap v d.z a ∧ ∀ i, d.N i → d.dbl v i := by
  have : Nonempty M := ⟨d.z⟩
  let R (_ p : M) := ∃ m n, op m n p ∧ d.na m m n
  have e (i m n : M) : (∃ p, op m n p ∧ R i p) ↔ d.na m m n := by
    constructor
    · rintro ⟨p,mn,s,t,st,b⟩
      obtain ⟨rfl,rfl⟩ := opUnique mn st
      exact b
    intro b
    obtain ⟨p,mn⟩ := z.pairSet m n
    exact ⟨p,mn,m,n,mn,b⟩
  have u (i m : M) (_ : d.N i) (nm : d.N m) :
      ∃! n, d.N n ∧ ∃ p, op m n p ∧ R i p := by
    obtain ⟨n,b⟩ := addExists z nm nm
    exact ⟨n,⟨b.2.2.1,(e i _ _).mpr b⟩,fun _ r => addUnique z ((e i _ _).mp r.2) b⟩
  obtain ⟨v,gv,b,step⟩ := (zf842 z).runSteps (F := d.w) na R (by fm) u
  have dbl (i : M) (ni : d.N i) : d.dbl v i := by
    obtain ⟨j,nj,ij⟩ := (zf842 z).next ni
    obtain ⟨m,im⟩ := gv.val ni
    obtain ⟨n,jn⟩ := gv.val nj
    exact ⟨j,m,n,ij,im,jn,(e i _ _).mp (step _ _ _ _ ij im jn)⟩
  exact ⟨v,⟨fn842.mp gv,fun _ n => .inl (dbl _ n),
    fun i n => ⟨i,n,subRefl _,dbl _ n⟩⟩,b,dbl⟩

theorem zeroDigitsExist (z : d.ZF) :
    ∃ v, d.num v ∧ ∀ i, d.N i → ap v i d.z := by
  have : Nonempty M := ⟨d.z⟩
  have nz := z.inductiveNat.1
  obtain ⟨v,gv,b,dbl⟩ := doublingDigits z d.z nz
  refine ⟨v,gv,(zf842 z).induct (fun i => ap v i d.z) (by fm) b ?_⟩
  intro i j ni ij ih
  obtain ⟨k,x,y,ik,ix,ky,xy⟩ := dbl _ ni
  obtain rfl := z.unique ij ik
  obtain rfl := apUnique gv.1 ix ih
  exact addUnique z xy (addZero z nz) ▸ ky

theorem canonical (z : d.ZF) (ad : d.AD) :
    ∃ C Y q O I, DegreeSpace ({ d with C := C, Y := Y, q := q, O := O, I := I }) := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨O,no,eo⟩ := zeroDigitsExist z
  obtain ⟨I,ni,ei,di⟩ := doublingDigits z d.o (nextN z z.inductiveNat.1 z.one)
  have m := zf822 z
  obtain ⟨C,ec⟩ := zf_binaryCarrier m
  obtain ⟨Y,ey⟩ := zf_degreeCarrier m
  have bc (x : M) : E x C ↔ binary x := (memDef _ _).symm.trans (ec _)
  have ca : spec C (fn d.N (el d.b)) := by
    intro x
    refine (bc _).trans ⟨?_,fun t => ⟨_,_,omega822 z,bit822 z,(graph822 _ _ _).mpr t⟩⟩
    rintro ⟨w,T,ow,bt,g⟩
    obtain rfl := zf_omega_unique m ow (omega822 z)
    have et := z.ext T d.b fun i => (memDef _ _).symm.trans ((bt i).trans
      (((bit822 z i).symm).trans (memDef _ _)))
    subst T
    exact (graph822 _ _ _).mp g
  let R (x y : M) := ∀ t, mem t y ↔ turingLe t x ∧ turingLe x t
  have u (x : M) (xc : E x C) : ∃! y, R x y := by
    obtain ⟨y,dy,un⟩ := zf_degreeOf m ((bc _).mp xc)
    exact ⟨y,dy.2,fun _ t => un _ ⟨dy.1,t⟩⟩
  have ty (x y : M) (xc : E x C) (r : R x y) : E y Y :=
    (memDef _ _).mp ((ey _).mpr ⟨x,(bc _).mp xc,r⟩)
  obtain ⟨q,gq,eq⟩ := (zf842 z).assign C R (by lfm) (el Y) u ty
  refine ⟨C,Y,q,O,I,⟨z.ext,z.empty,z.one,z.two,z.pairing,z.union,z.power,
    z.inductiveNat,z.leastNat,z.foundation,z.separation,z.replacement⟩,ad,ca,no,eo,⟨ni,ei,fun _ n _ => di _ n⟩,fn842.mp gq,
    fun _ t => (ey _).mp ((memDef _ _).mpr t),?_⟩
  intro x y xy
  exact ⟨(bc _).mp ((eq _ _).mp xy).1,((eq _ _).mp xy).2⟩

end IU846
