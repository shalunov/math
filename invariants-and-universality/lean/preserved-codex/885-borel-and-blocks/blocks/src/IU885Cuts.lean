import IU885Arithmetic

/-! Exact lower cuts for the public internal construction. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {x y z t a b c d v p X Y A B U : M}

abbrev Price (M : Type u) [lang.Structure M] [ZF M] := Q (zf822 M)
noncomputable def code (t : Price M) : M := op t.a.val t.b.val

theorem op_agree (j : IU845.OP a b p) (k : IU845.OP c d p) : a = c ∧ b = d :=
  op_inj ((op_spec.mp j).symm.trans (op_spec.mp k))

theorem frac822 (h : IU845.Frac (ωₘ : M) p) :
    ∃ t : Price M, p = code t ∧ t < 1 := by
  obtain ⟨a,b,ha,hb,l,k⟩ := h
  let t := ratOf (zf822 M) (a:=a) (b:=b) ⟨nat822.mpr ha,nat822.mpr hb,fun e => e a l⟩
  refine ⟨t,op_spec.mp k,?_⟩
  change t.a * 1 < 1 * t.b
  rw [mul_one,one_mul]
  exact l

theorem lt_one (t : Price M) : t < 1 ↔ t.a.val ∈ₘ t.b.val := by
  change t.a * 1 < 1 * t.b ↔ _
  rw [mul_one,one_mul]
  rfl

theorem below_price (r t : Price M) :
    IU845.Below ωₘ (code r) t.a.val t.b.val ↔ r < t := by
  have h := (ratio_agree r.frac t.frac).trans (Q.ratio_iff r t)
  refine ⟨?_,fun l => ⟨_,_,op_spec.mpr rfl,h.mpr l⟩⟩
  rintro ⟨a,b,e,l⟩
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp e).symm
  exact h.mp l

theorem less_price (r t : Price M) :
    IU845.Less ωₘ (code r) (code t) ↔ r < t := by
  refine ⟨?_,fun l => ⟨_,_,op_spec.mpr rfl,(below_price r t).mpr l⟩⟩
  rintro ⟨a,b,e,l⟩
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp e).symm
  exact (below_price r t).mp l

theorem typed_cut (u : unitCut v) (h : p ∈ₘ v) : IU845.Frac ωₘ p := by
  obtain ⟨a,b,e,t,l⟩ := u.1 p h
  exact ⟨a,b,nat822.mp t.1,nat822.mp t.2.1,l,e⟩

theorem app_code (t : Price M) : code t ∈ₘ v ↔ IU822Internal.app v t.a.val t.b.val :=
  edge_iff.symm.trans app822.symm

theorem cut_agree (u : unitCut v) : IU845.UnitCut ωₘ v := by
  refine ⟨fun _ => typed_cut u,fun p h => ?_⟩
  obtain ⟨t,rfl,_⟩ := frac822 h
  change code t ∈ₘ v ↔ ∃ q, q ∈ₘ v ∧ IU845.Less ωₘ (code t) q
  rw [app_code,u.2 _ _ t.frac]
  constructor
  · rintro ⟨a,b,f,e,l⟩
    let r := ratOf (zf822 M) f
    exact ⟨code r,(app_code r).mpr e,(less_price _ _).mpr ((Q.ratio_iff t r).mp l)⟩
  · rintro ⟨q,j,l⟩
    obtain ⟨r,rfl,_⟩ := frac822 (typed_cut u j)
    exact ⟨_,_,r.frac,(app_code _).mp j,(Q.ratio_iff _ _).mpr ((less_price t r).mp l)⟩

theorem value_agree (u : rationalValue v a b) : IU845.FractionValue ωₘ a b v := by
  intro p
  constructor
  · intro k
    have j := typed_cut u.1 k
    obtain ⟨t,rfl,_⟩ := frac822 j
    exact ⟨j,_,_,op_spec.mpr rfl,(ratio_agree t.frac u.2.1).mpr
      ((u.2.2 _ _ t.frac).mp ((app_code _).mp k))⟩
  · rintro ⟨j,m⟩
    obtain ⟨t,rfl,_⟩ := frac822 j
    obtain ⟨_,_,e,l⟩ := m
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp e).symm
    exact (app_code t).mpr ((u.2.2 _ _ t.frac).mpr ((ratio_agree t.frac u.2.1).mp l))

theorem sum_pair (r t : Price M) :
    IU845.SumFrac ωₘ (code r) (code t) (r+t).a.val (r+t).b.val := by
  have m (i j : Num (zf822 M)) : IU845.Mul ωₘ i.val j.val (i*j).val :=
    (mul_agree (nat822.mp i.ok) (nat822.mp j.ok)).mpr (i.muls j)
  have a (i j : Num (zf822 M)) : IU845.Add ωₘ i.val j.val (i+j).val :=
    (add_agree (nat822.mp i.ok) (nat822.mp j.ok)).mpr (i.adds j)
  exact ⟨_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,m _ _,m _ _,a _ _,m _ _⟩

theorem sum_unique {p q a b c d : M} (u : IU845.SumFrac ωₘ p q a b)
    (v : IU845.SumFrac ωₘ p q c d) : a = c ∧ b = d := by
  have Z := IU851.Join.host (model M)
  have O := IU851.Join.sameOmega (model M)
  obtain ⟨i,j,k,l,s,t,e,f,x,y,h,r⟩ := u
  obtain ⟨_,_,_,_,_,_,e',f',x',y',h',r'⟩ := v
  obtain ⟨rfl,rfl⟩ := op_agree e e'
  obtain ⟨rfl,rfl⟩ := op_agree f f'
  obtain rfl := x.unique Z O x'
  obtain rfl := y.unique Z O y'
  exact ⟨h.unique Z O h',r.unique Z O r'⟩

theorem price_read (h : coinValue X x) (t : Price M) : code t ∈ₘ x ↔ below X t :=
  (app_code t).trans (h.read t)

theorem price_type (hx : cantorSubset X) (h : coinValue X x) (a : p ∈ₘ x) :
    ∃ t : Price M, p = code t ∧ below X t := by
  obtain ⟨t,rfl,_⟩ := frac822 (typed_cut (h.unit (zf822 M) hx) a)
  exact ⟨t,rfl,(price_read h t).mp a⟩

theorem price_mono (hx : cantorSubset X) (h : coinValue X x) (j : coinValue Y y) (s : Sub X Y) :
    IU845.Sub x y := by
  intro p hp
  obtain ⟨t,rfl,k⟩ := price_type hx h hp
  exact (price_read j t).mpr (k.mono s)
end InvariantsUniversality.Internal884.Q885.Transfer
