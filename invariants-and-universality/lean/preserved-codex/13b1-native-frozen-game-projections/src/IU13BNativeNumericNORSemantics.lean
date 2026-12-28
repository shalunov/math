import IU13BNativeNumericNORRows

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B.ModelBT.Wadge.Projective
variable {M : ZFCModel.{0}}

def NumericClear (M : ZFCModel.{0}) (q S a b i z : M.obj) :=
  (¬∃ n, M.mem n M.omega ∧ M.mem n a ∧ NRRead M q S (nrNat M 2) i n) ∧
  ¬∃ j, M.mem j M.omega ∧ NRRead M q S (nrNat M 1) i j ∧ M.atPair b j z

def NumericReject (M : ZFCModel.{0}) (q S a b i z v : M.obj) :=
  (∃ n, M.mem n M.omega ∧ M.mem n a ∧ NRRead M q S (nrNat M 2) i n ∧
    NRRead M q S (nrNat M 3) n v) ∨
  ∃ j, M.mem j M.omega ∧ NRRead M q S (nrNat M 1) i j ∧
    NRRead M q S (nrNat M 4) j v ∧ M.atPair b j z

def NumericValid (M : ZFCModel.{0}) (q S a b z : M.obj) :=
  ∀ i, M.mem i M.omega → NRRead M q S (nrNat M 0) i M.empty →
    ∀ v, M.mem v M.omega → M.atPair b i v →
      (v = z → NumericClear M q S a b i z) ∧ (v ≠ z → NumericReject M q S a b i z v)

/-- The serial arithmetic check uses only model naturals, the frozen
book real, the input real, and a graph on model naturals. -/
def NumericFrozenTest (M : ZFCModel.{0}) (q S : M.obj) (sign : Bool) (a b : M.obj) :=
  ∃ z i, M.mem z M.omega ∧ M.mem i M.omega ∧
    NRRead M q S (nrNat M 5) z M.empty ∧ NRRead M q S (nrNat M 6) i M.empty ∧
    NumericValid M q S a b z ∧ (if sign then M.atPair b i z else ¬M.atPair b i z)

variable {q S A I L K B D z x a b : M.obj}

private theorem nr_same_label (c : Codebook M A I z B D) {u w i : M.obj}
    (ui : M.atPair I u i) (wi : M.atPair I w i) : u = w :=
  c.idxInj u w (pair_domain c.idx ui).1 (pair_domain c.idx wi).1
    ((map_at c.idx ui).trans (map_at c.idx wi).symm)

private theorem nr_read_at (c : Codebook M A I z B D) {u i v : M.obj}
    (ui : M.atPair I u i) : Read M I b u v ↔ M.atPair b i v := by
  constructor
  · rintro ⟨j,uj,h⟩
    have ij := (map_at c.idx uj).symm.trans (map_at c.idx ui)
    exact ij ▸ h
  · exact fun h => ⟨i,ui,h⟩

theorem numeric_valid_iff (c : Codebook M A I z B D) (rh : NRRows M q S A I L K B D z x)
    (ar : real M a) (bm : M.Map b M.omega M.omega) :
    NumericValid M q S a b z ↔ Valid M A L K I z B D a b := by
  obtain ⟨node,edge,key,bits,child,_,_⟩ := rh
  have an (n) (aN : M.mem n a) := (M.laws.power_spec _ _).mp ar n aN
  have links {y i j} (yi : M.atPair I y i) (jn : M.mem j M.omega) :
      NRRead M q S (nrNat M 2) i j ↔ M.atPair K y j :=
    (key _ _ (pair_domain c.idx yi).2 jn).trans
      ⟨by rintro ⟨t,_,ti,tk⟩; exact nr_same_label c ti yi ▸ tk,
       fun h => ⟨y,(pair_domain c.idx yi).1,yi,h⟩⟩
  have children {y i j} (yi : M.atPair I y i) (jn : M.mem j M.omega) :
      NRRead M q S (nrNat M 1) i j ↔ ∃ u, M.mem u A ∧ M.atPair I u j ∧ M.atPair L y u :=
    (edge _ _ (pair_domain c.idx yi).2 jn).trans
      ⟨by rintro ⟨t,u,_,hu,ti,uj,l⟩; exact ⟨u,hu,uj,nr_same_label c ti yi ▸ l⟩,
       by rintro ⟨u,hu,uj,l⟩; exact ⟨y,u,(pair_domain c.idx yi).1,hu,yi,uj,l⟩⟩
  have clear {y i} (yi : M.atPair I y i) :
      NumericClear M q S a b i z ↔ Clear M A L K I z a b y := by
    unfold NumericClear Clear
    refine and_congr (not_congr ⟨?_,?_⟩) (not_congr ⟨?_,?_⟩)
    · rintro ⟨n,hn,na,l⟩
      exact ⟨n,na,(links yi hn).mp l⟩
    · rintro ⟨n,na,l⟩
      exact ⟨n,an n na,na,(links yi (an n na)).mpr l⟩
    · rintro ⟨j,jn,l,h⟩
      obtain ⟨u,ua,uj,yu⟩ := (children yi jn).mp l
      exact ⟨u,ua,yu,(nr_read_at c uj).mpr h⟩
    · rintro ⟨u,ua,yu,j,uj,h⟩
      have jn := (pair_domain c.idx uj).2
      exact ⟨j,jn,(children yi jn).mpr ⟨u,ua,uj,yu⟩,h⟩
  have reject {y i v} (yi : M.atPair I y i) (vn : M.mem v M.omega) :
      NumericReject M q S a b i z v ↔ Rejects M A L K I z B D a b y v := by
    unfold NumericReject Rejects
    refine or_congr ⟨?_,?_⟩ ⟨?_,?_⟩
    · rintro ⟨n,hn,na,l,h⟩
      exact ⟨n,na,(links yi hn).mp l,(bits _ _ hn vn).mp h⟩
    · rintro ⟨n,na,l,h⟩
      have hn := an n na
      exact ⟨n,hn,na,(links yi hn).mpr l,(bits _ _ hn vn).mpr h⟩
    · rintro ⟨j,jn,l,d,h⟩
      obtain ⟨u,ua,uj,yu⟩ := (children yi jn).mp l
      exact ⟨u,j,ua,yu,uj,(child _ _ jn vn).mp d,(nr_read_at c uj).mpr h⟩
    · rintro ⟨u,j,ua,yu,uj,d,h⟩
      have jn := (pair_domain c.idx uj).2
      exact ⟨j,jn,(children yi jn).mpr ⟨u,ua,uj,yu⟩,(child _ _ jn vn).mpr d,(nr_read_at c uj).mp h⟩
  constructor
  · intro h y ya v read
    have addr := c.idx.2 _ ya
    have rb := (nr_read_at c addr.2).mp read
    have s := h _ addr.1 ((node _ addr.1).mpr ⟨y,ya,addr.2⟩) _ (pair_domain bm rb).2 rb
    exact ⟨fun e => (clear addr.2).mp (s.1 e),
      fun e => (reject addr.2 (pair_domain bm rb).2).mp (s.2 e)⟩
  · intro h i in' ni v vn rv
    obtain ⟨y,ya,yi⟩ := (node _ in').mp ni
    have s := h y ya _ ((nr_read_at c yi).mpr rv)
    exact ⟨fun e => (clear yi).mpr (s.1 e),fun e => (reject yi vn).mpr (s.2 e)⟩

theorem numeric_frozen_test_iff (c : Codebook M A I z B D) (xr : M.mem x A)
    (rh : NRRows M q S A I L K B D z x) (ar : real M a)
    (bm : M.Map b M.omega M.omega) (sgn : Bool) :
    NumericFrozenTest M q S sgn a b ↔ FrozenTest M A I z B D L K x sgn a b := by
  have nrZ := rh.2.2.2.2.2.1
  have nrX := rh.2.2.2.2.2.2
  constructor
  · rintro ⟨Z,i,zn,in',Zr,ir,val,sg⟩
    obtain rfl := (nrZ _ zn).mp Zr
    have xi := (nrX _ in').mp ir
    refine ⟨(numeric_valid_iff c rh ar bm).mp val,?_⟩
    cases sgn
    · exact (not_congr (nr_read_at c xi)).mpr sg
    · exact (nr_read_at c xi).mpr sg
  · rintro ⟨val,sg⟩
    have xi := c.idx.2 _ xr
    refine ⟨z,_,c.zeroNat,xi.1,(nrZ _ c.zeroNat).mpr rfl,(nrX _ xi.1).mpr xi.2,
      (numeric_valid_iff c rh ar bm).mpr val,?_⟩
    cases sgn
    · exact (not_congr (nr_read_at c xi.2)).mp sg
    · exact (nr_read_at c xi.2).mp sg

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

