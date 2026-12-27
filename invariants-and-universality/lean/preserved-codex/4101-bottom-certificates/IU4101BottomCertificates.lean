import IU4101BottomFiniteCode

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
noncomputable section
namespace IU4101BottomCertificates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Allows (w : N M) (b : M.obj) :=
  ∀ j : N M, j < lo w → Fits (view M (read M b (lo (look w j)).v)) (hi (look w j))

def Situated (d : M.obj) (w : N M) :=
  ∀ j : N M, j < lo w → M.mem (lo (look w j)).v d

theorem allow_code {w : Γ → N M} {b : Γ → M.obj} (dw : Num A w) (db : V A b) :
    D A (fun t => Allows (w t) (b t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  apply D.imp (j.lt dw.up.lo)
  let u := dw.up.look j
  apply D.allN
  let k := Num.norm (V.last A.up)
  exact (k.lt u.hi.up.lo).imp
    (((RV.view (db.up.rd u.lo.v)).bit.up.call k).eq (u.hi.up.look k).bool)

theorem situated_code {d : Γ → M.obj} {w : Γ → N M} (dd : V A d) (dw : Num A w) :
    D A (fun t => Situated (d t) (w t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dw.up.lo).imp ((dw.up.look j).lo.v.mem dd.up)

def Certifies (d U : M.obj) (w : N M) :=
  Situated d w ∧ ∀ b, IU311Internal.Fits M d M.empty b → Allows w b → M.mem b U

theorem certifies_code {d U : Γ → M.obj} {w : Γ → N M}
    (dd : V A d) (dU : V A U) (dw : Num A w) :
    D A (fun t => Certifies (d t) (U t) (w t)) := by
  apply D.and (situated_code dd dw)
  apply D.all
  let b := V.last A
  exact (IU311Internal.dFits dd.up (V.const _) b).imp
    ((allow_code dw.up b).imp (b.mem dU.up))

def witnessBank (d Q : M.obj) :=
  IU311Internal.cut M M.omega
    (fun i => Certifies d (read M Q (lo (asN M i)).v) (hi (asN M i)))

theorem witness_bank_code {d Q : Γ → M.obj} (dd : V A d) (dq : V A Q) :
    V A (fun t => witnessBank (d t) (Q t)) :=
  IU311Internal.vCut (V.const _) (certifies_code dd.up
    (dq.up.rd (Num.norm (V.last A)).lo.v) (Num.norm (V.last A)).hi)

theorem witness_bank_exact (d Q : M.obj) (j w : N M) :
    M.mem (cp j w).v (witnessBank d Q) ↔ Certifies d (read M Q j.v) w := by
  unfold witnessBank
  rw [IU311Internal.mem_cut _ (certifies_code (V.const d)
    ((V.const Q).rd (Num.norm (V.root M)).lo.v) (Num.norm (V.root M)).hi),
    and_iff_right (cp j w).ok,asN_v,lo_cp,hi_cp]

theorem prefix_exact (r : Real M) (n : N M) : Fits r (tab n (bit r)) := by
  intro i hi
  change i < lo (tab n (bit r)) at hi
  rw [lo_tab] at hi
  rw [look_tab (bitIn _) hi,bit_bool]

/-- A test on any actual internally finite set of physical slots is
    faithfully represented by a single natural number. -/
theorem code_cylinder {d a b : M.obj} (dnum : M.sub d M.omega) (ad : M.sub a d)
    (small : IU311Internal.Small M a) (h : IU311Internal.ArrayOn M d b) (width : N M) :
    ∃ w : N M, Situated d w ∧ Allows w b ∧
      ∀ y, IU311Internal.ArrayOn M d y →
        (Allows w y ↔ IU311Internal.cylinder M a width b y) := by
  obtain ⟨n,p,roster⟩ := IU311Internal.finite_roster small
  let ix (j : N M) := asN M (read M p j.v)
  let target (i : M.obj) := view M (read M b i)
  let encode (j : N M) := cp (ix j) (tab width (bit (target (ix j).v)))
  have hE : Inside encode := by
    let j := Num.norm (V.root M)
    let i := Num.norm ((V.const p).rd j.v)
    exact graph_exists (i.cp ((Num.const width).tab (RV.view ((V.const b).rd i.v)).bit))
  let w := tab n encode
  have len : lo w = n := lo_tab _ _
  have read (j : N M) (jn : j < n) :
      lo (look w j) = ix j ∧ hi (look w j) = tab width (bit (target (ix j).v)) := by
    change lo (look (tab n encode) j) = _ ∧ hi (look (tab n encode) j) = _
    rw [look_tab hE jn]
    exact ⟨lo_cp _ _,hi_cp _ _⟩
  have realIndex (j : N M) (jn : j < n) :
      (ix j).v = IU823FO.read M p j.v ∧ M.mem (ix j).v a := by
    have hj := (roster.range (IU823FO.read M p j.v)).mpr ⟨j.v,jn,rfl⟩
    have e : (ix j).v = IU823FO.read M p j.v :=
      congrArg N.v (asN_v (⟨_,dnum _ (ad _ hj)⟩ : N M))
    exact ⟨e,e.symm ▸ hj⟩
  refine ⟨w,?_,?_,fun y hy => ?_⟩
  · intro j jw
    have jn : j < n := len ▸ jw
    rw [(read j jn).1]
    exact ad _ (realIndex j jn).2
  · intro j jw
    have jn : j < n := len ▸ jw
    rw [(read j jn).1,(read j jn).2]
    exact prefix_exact (target (ix j).v) width
  · have helper (i : M.obj) (ia : M.mem i a) :
        Fits (view M (IU823FO.read M y i)) (tab width (bit (target i))) ↔
          ∀ k : N M, k < width → (M.mem k.v (IU823FO.read M b i) ↔ M.mem k.v (IU823FO.read M y i)) := by
      have hx := h.2 _ (ad _ ia)
      have hy' := hy.2 _ (ad _ ia)
      obtain ⟨v,vv⟩ := (IU311Internal.real_iff _ _).mp hx
      obtain ⟨r,rr⟩ := (IU311Internal.real_iff _ _).mp hy'
      unfold target
      rw [vv,rr,view_eq,view_eq]
      constructor
      · intro good k kw
        have kl : k < lo (tab width (bit v)) := by rwa [lo_tab]
        have p := (prefix_exact v width k kl).trans (good k kl).symm
        exact IU821FO.bit_one.symm.trans ((Iff.of_eq (congrArg (· = (1 : N M)) p)).trans IU821FO.bit_one)
      · intro match' k kl
        have kw : k < width := by rwa [lo_tab] at kl
        have e := match' k kw
        have bv : bit r k = bit v k := by unfold bit; simp only [e]
        exact bv.trans (prefix_exact v width _ kl)
    constructor
    · intro allowed i ia
      obtain ⟨x,xn,r⟩ := (roster.range i).mp ia
      let j : N M := ⟨x,IU311Internal.bounded_nat n x xn⟩
      have jn : j < n := xn
      have jw : j < lo w := len.symm ▸ jn
      have eq : (ix j).v = i := (realIndex j jn).1.trans r
      have py := allowed j jw
      rw [(read j jn).1,(read j jn).2,eq] at py
      exact (helper i ia).mp py
    · intro cyl j jw
      have jn : j < n := len ▸ jw
      rw [(read j jn).1,(read j jn).2]
      exact (helper _ (realIndex j jn).2).mpr (cyl _ (realIndex j jn).2)

/-- Exact global countable set of genuine cylinder witnesses, chosen
    once from the test bank and independent of the input record names. -/
theorem actual_witness_bank {d Q : M.obj} (dnum : M.sub d M.omega)
    (tQ : IU311Internal.Tests M d M.empty Q) (j : N M) {b : M.obj}
    (hb : IU311Internal.ArrayOn M d b) :
    M.mem b (read M Q j.v) ↔
      ∃ w : N M, M.mem (cp j w).v (witnessBank d Q) ∧ Allows w b := by
  constructor
  · intro h
    obtain ⟨a,sm,ad,n,inside⟩ := (tQ.2 j).1 b ⟨hb,IU311Internal.empty_sub _⟩ h
    obtain ⟨w,s,ab,read⟩ := code_cylinder dnum ad sm hb n
    exact ⟨w,(witness_bank_exact d Q j w).mpr
      ⟨s,fun y hy wy => inside _ hy ((read y hy.1).mp wy)⟩,ab⟩
  · rintro ⟨w,wit,wa⟩
    exact ((witness_bank_exact d Q j w).mp wit).2 _ ⟨hb,IU311Internal.empty_sub _⟩ wa

end IU4101BottomCertificates
