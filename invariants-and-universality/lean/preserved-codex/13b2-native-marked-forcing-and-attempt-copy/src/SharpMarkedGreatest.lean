import SharpMarkedPruneStep
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

theorem sharp_bsafe_cert (M : Presentation O) {R C J U : V.obj}
    (pairs : V.Product U U J) (rows : V.Product M.carrier J R)
    (stock : sharpNameStock (O := O) U) (cr : V.sub C R) :
    (SharpBoundedFormula.allMem 0 sharpBPruneFate).sat V (sharpPruneFrame M C J U) ↔
      Certificate O C := by
  change (∀ z, V.mem z C → sharpBPruneFate.sat V (push z (sharpPruneFrame M C J U))) ↔ _
  constructor
  · intro h p a b t
    obtain ⟨i,x,y,_,_,_,eq,ab,ba⟩ := (sharp_bprune_fate_sat M pairs stock).mp (h _ t.2)
    have e := ordered_inj (M := V) eq
    have e' := ordered_inj (M := V) e.2
    exact e.1 ▸ e'.1 ▸ e'.2 ▸ ⟨ab,ba⟩
  · intro h z zc
    obtain ⟨p,t,pp,tj,rfl⟩ := (rows z).mp (cr _ zc)
    obtain ⟨a,b,au,bu,rfl⟩ := (pairs t).mp tj
    obtain ⟨ab,ba⟩ := h p a b ⟨(M.valid p).mp pp,zc⟩
    exact (sharp_bprune_fate_sat M pairs stock).mpr ⟨p,a,b,pp,au,bu,rfl,ab,ba⟩

theorem sharp_marked_greatest_internal_certificate (M : Presentation O)
    {B R J U : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (rc : sharpLiteralConstructible V B R) (jc : sharpLiteralConstructible V B J)
    (uc : sharpLiteralConstructible V B U) (pairs : V.Product U U J)
    (rows : V.Product M.carrier J R) (stock : sharpNameStock (O := O) U) :
    ∃ K, sharpLiteralConstructible V B K ∧ V.sub K R ∧ Certificate O K ∧
      ∀ C, sharpLiteralConstructible V B C → V.sub C R → Certificate O C → V.sub C K := by
  obtain ⟨Pow,powc,rpow⟩ := sharp_marked_internal_power rc
  let s := push M.carrier (push M.edges (push J (V.env U)))
  have sc (n : Nat) : sharpLiteralConstructible V B (s n) := by
    rcases n with _|_|_|n
    · exact pc
    · exact lc
    · exact jc
    · exact uc
  let test := SharpBoundedFormula.allMem 0 sharpBPruneFate
  obtain ⟨Bag,bagc,rbag⟩ := sharp_marked_separation V B Pow powc test.compile s (fun i _ => sc i)
  have members (c : V.obj) : V.mem c Bag ↔
      sharpLiteralConstructible V B c ∧ V.sub c R ∧ Certificate O c := by
    rw [rbag,rpow]
    refine ⟨fun ⟨⟨cc,cr⟩,h⟩ => ⟨cc,cr,?_⟩,fun ⟨cc,cr,h⟩ => ⟨⟨cc,cr⟩,?_⟩⟩
    · exact (sharp_bsafe_cert M pairs rows stock cr).mp
        ((test.absolute _ (sharp_literal_constructible_transitive V B) _
          (fun n => by cases n with | zero => exact cc | succ n => exact sc n)).mp h)
    · exact (test.absolute _ (sharp_literal_constructible_transitive V B) _
        (fun n => by cases n with | zero => exact cc | succ n => exact sc n)).mpr
          ((sharp_bsafe_cert M pairs rows stock cr).mpr h)
  let K := V.sUnion Bag
  have ksub : V.sub K R := fun z zk => by
    obtain ⟨c,cb,zc⟩ := (V.laws.union_spec _ _).mp zk
    exact ((members c).mp cb).2.1 _ zc
  have incl (c : V.obj) (cb : V.mem c Bag) : V.sub c K :=
    fun z zc => (V.laws.union_spec _ _).mpr ⟨c,cb,zc⟩
  have kcert : Certificate O K := by
    intro p a b t
    obtain ⟨c,cb,zc⟩ := (V.laws.union_spec _ _).mp t.2
    obtain ⟨h,j⟩ := ((members c).mp cb).2.2 p a b ⟨t.1,zc⟩
    constructor
    · intro q x rq e
      obtain ⟨r,y,rr,er,ok⟩ := h q x rq e
      exact ⟨r,y,rr,er,ok.1,incl c cb _ ok.2⟩
    · intro q x rq e
      obtain ⟨r,y,rr,er,ok⟩ := j q x rq e
      exact ⟨r,y,rr,er,ok.1,incl c cb _ ok.2⟩
  exact ⟨K,sharp_marked_union bagc,ksub,kcert,
    fun c cc cr hc => incl c ((members c).mpr ⟨cc,cr,hc⟩)⟩
end IU13B2.Dyadic.InternalTree.Loom
