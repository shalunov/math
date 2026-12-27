import SignedConstants1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S f m L A : M.obj}

def AbsoluteGraph (s : ScalarSystem M) (S f L A : M.obj) :=
  Magnitude M S s.R A ∧ ∀ z, M.mem z S →
    let zero := positiveCode (0 : MagnitudeCut s)
    let a := M.ordered M.empty (M.app A z)
    M.mem a S ∧ M.atPair L zero a ∧
      ((M.atPair L zero z ∧ a = z) ∨ (M.atPair L z zero ∧ joinVal M f z a = zero))

theorem RealLine.absolute (o : RealLine s S f m L) (ab : Magnitude M S s.R A) :
    AbsoluteGraph s S f L A := by
  have z := positive_rep (0 : MagnitudeCut s)
  have le (i : MagnitudeCut s) :
      M.atPair L (positiveCode (0 : MagnitudeCut s)) (positiveCode i) := by
    apply (o.compare z (positive_rep i)).mpr
    rw [Lean.Grind.Semiring.add_zero]
    exact val_zero _
  refine ⟨ab,fun v hv => ?_⟩
  dsimp only
  rcases (o.signed _).mp hv with ⟨b,h,rfl⟩|⟨b,h,k,rfl⟩
  · let i : MagnitudeCut s := ⟨b,h⟩
    rw [ab.2 _ _ _ hv rfl]
    exact ⟨hv,le i,.inl ⟨le i,rfl⟩⟩
  let i : MagnitudeCut s := ⟨b,h⟩
  have neg : Parts (M.ordered M.one b) (0 : MagnitudeCut s) i :=
    .inr ⟨rfl,rfl,fun e => k (congrArg MagnitudeCut.obj e)⟩
  rw [ab.2 _ _ _ hv rfl]
  refine ⟨(positive_rep i).mem o.signed,le i,.inr ⟨?_,
    (o.add.2 _ _ _ _ _ _ neg.rep (positive_rep i)).equal z (by grind)⟩⟩
  apply (o.compare neg.rep z).mpr
  rw [Lean.Grind.Semiring.add_zero]
  exact val_zero _

def PositiveBanach (M : ZFCModel.{0}) :=
  ∃ s : ScalarSystem M, ∃ S A f m L half two T U,
    Fractions M s.Q ∧ Below M s.R ∧ Below M S ∧ RealLine s S f m L ∧
    FieldLaws M S f m (M.ordered M.empty s.Q) (M.ordered M.empty s.w) ∧
    OrderedLaws M S f m L (M.ordered M.empty s.Q) ∧ SupremumProperty M S L ∧
    AbsoluteGraph s S f L A ∧ M.mem half S ∧ M.mem two S ∧
    joinVal M f half half = M.ordered M.empty s.w ∧
    joinVal M f (M.ordered M.empty s.w) (M.ordered M.empty s.w) = two ∧
    RowPowers M s.Q T U ∧
    ∀ p, M.mem p S → M.atPair L two p → p ≠ two →
      ∃ P, p = M.ordered M.empty (M.app A p) ∧
        Exponent M s.Q s.R T U (M.app A p) s.f P ∧ RealUniversal s S A f m P half

/-- The field, order, magnitude, constants and exponent tests use one
    internal cut system. No actions beyond the signed module structure
    are demanded of the guests. -/
theorem positive_real_banach (M : ZFCModel.{0}) (gch : M.GCH) : PositiveBanach M := by
  obtain ⟨Q,R,S,A,f,g,w,h,t,T,U,q,c,l,ab,small,ss,hv,hr,tv,tr,rows,hosts⟩ :=
    positive_banach_cuts M gch
  let s : ScalarSystem M := ⟨Q,R,f,g,w,c⟩
  let u : MagnitudeCut s := ⟨h,hv⟩
  let v : MagnitudeCut s := ⟨t,tv⟩
  obtain ⟨F,J,L,o⟩ := real_line s l
  obtain ⟨two,half⟩ := Principal.constants (u := u) (v := v) ⟨q,rows⟩ hr tr
  have unit : positiveCode (1 : MagnitudeCut s) = M.ordered M.empty s.w := by
    unfold positiveCode
    rw [MagnitudeCut.one_obj]
  have fld := o.field
  rw [unit] at fld
  refine ⟨s,S,A,F,J,L,positiveCode u,positiveCode v,T,U,q,small,ss,o,fld,o.ordered,o.complete,
    o.absolute ab,(positive_rep u).mem l,(positive_rep v).mem l,?_,?_,rows,?_⟩
  · rw [o.pos_add,half,unit]
  · rw [← unit,o.pos_add,two]
  intro p hp he hn
  obtain ⟨y,k,n,d⟩ := o.exponent ab v hp he hn
  obtain ⟨P,_,e,_,host⟩ := hosts _ y k n
  exact ⟨P,d,e,o.universal ab hv host⟩

end IU1796.History
