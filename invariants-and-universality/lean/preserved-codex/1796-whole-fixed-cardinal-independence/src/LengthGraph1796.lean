import EnergySup1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {o : Curve s} {W F B : M.obj} {x y z : Vec s W} {a b : MagnitudeCut s}

theorem Bound.length (h : Bound o B x a) : ∃ b, Length o B x b := by
  obtain ⟨r,t⟩ := h.attains
  obtain ⟨u,m,e⟩ := o.exponent.onto _ r.valid
  have v : o.atCut ⟨u,m⟩ = r := MagnitudeCut.unique e
  exact ⟨⟨u,m⟩,show Energy o B x _ from v.symm ▸ t⟩

theorem Length.le (h : Length o B x a) (t : Bound o B x (o.atCut b)) : a ≤ b :=
  o.exponent.reflects_order a.valid b.valid (h.2 _ t)

theorem Length.unique (h : Length o B x a) (t : Length o B x b) : a = b :=
  val_unique (h.le t.1) (t.le h.1)

theorem Length.scale (h : Length o B x a) (d : MagnitudeCut s)
    (e : ∀ i hi, y.get i hi = d * x.get i hi) : Length o B y (d*a) := by
  unfold Length
  rw [o.mul]
  exact Energy.scale h d e

theorem Length.zero (h : Length o B x a) (k : a = 0) : ∀ i hi, x.get i hi = 0 := by
  have b := h.1
  rw [k,o.zero] at b
  exact b.definite

theorem Length.triangle (h : Length o B x a) (t : Length o B y b)
    (l : ∀ i hi, z.get i hi ≤ x.get i hi + y.get i hi) :
    Bound o B z (o.atCut (a+b)) := bound_triangle h.1 t.1 h.zero t.zero l

def LengthGraph (o : Curve s) (W B L : M.obj) :=
  ∀ x : Vec s W, ∀ a : MagnitudeCut s, M.atPair L x.raw a.obj ↔ Length o B x a

theorem length_graph (h : Bank s W F) (o : Curve s) (B : M.obj) :
    ∃ L, LengthGraph o W B L := by
  obtain ⟨E,e⟩ := score_graph h
  obtain ⟨H,b⟩ := price_graph h e o B
  obtain ⟨P,p⟩ := bounds_graph h e b
  obtain ⟨L,l⟩ := M.relate F s.R (push o.P (push s.R (M.env P)))
    (fun u => ∃ v, M.atPair (u 2) (u 1) v ∧ M.atPair (u 4) (u 0) v ∧
      ∀ d, M.mem d (u 3) → M.atPair (u 4) (u 0) d → M.sub d v) (by sets16410)
  change M.Rel F s.R L (fun r t => ∃ v, M.atPair o.P t v ∧ M.atPair P r v ∧
    ∀ d, M.mem d s.R → M.atPair P r d → M.sub d v) at l
  refine ⟨L,?_⟩
  intro x a
  rw [l.2 _ _ (h.contains x) a.valid]
  constructor
  · rintro ⟨v,m,j,k⟩
    rw [← map_at o.exponent.map m] at j k
    exact ⟨(p x (o.atCut a)).mp j,fun d t => k _ d.valid ((p x d).mpr t)⟩
  exact fun t => ⟨_,(o.exponent.map.2 _ a.valid).2,(p x (o.atCut a)).mpr t.1,
    fun d hd j => t.2 _ ((p x ⟨d,hd⟩).mp j)⟩

end IU1796.Lower
