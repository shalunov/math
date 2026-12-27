import HullGroup1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

/-- Test relative openness locally, quantifying over the actual ambient topology. -/
def Relative (M : ZFCModel.{0}) (t S V : M.obj) : Prop :=
  ∀ x, M.mem x V → ∃ U, M.mem U t ∧ M.mem x U ∧
    ∀ y, M.mem y S → M.mem y U → M.mem y V

def TraceTopology (M : ZFCModel.{0}) (t S s : M.obj) : Prop :=
  ∀ V, M.mem V s ↔ M.sub V S ∧ Relative M t S V

theorem trace_exists (M : ZFCModel.{0}) (t S : M.obj) :
    ∃ s, TraceTopology M t S s := by
  obtain ⟨s,h⟩ := M.cut (M.power S) (push t (M.env S))
    (fun v => Relative M (v 1) (v 2) (v 0)) (by unfold Relative; sets16410)
  exact ⟨s,fun V => (h V).trans (and_congr_left' (M.laws.power_spec _ _))⟩

variable {S s U V : M.obj}

theorem meet (M : ZFCModel.{0}) (U V : M.obj) :
    ∃ W, ∀ x, M.mem x W ↔ M.mem x U ∧ M.mem x V :=
  M.cut U (M.env V) (fun v => M.mem (v 0) (v 1)) (by sets16410)

theorem trace_open (r : TraceTopology M t S s) (ht : M.mem U t) :
    ∃ W, M.mem W s ∧ ∀ x, M.mem x W ↔ M.mem x S ∧ M.mem x U := by
  obtain ⟨W,h⟩ := meet M S U
  exact ⟨W,(r W).mpr ⟨fun x hx => ((h x).mp hx).1,
    fun x hx => ⟨U,ht,((h x).mp hx).2,fun y a b => (h y).mpr ⟨a,b⟩⟩⟩,h⟩

/-- The local criterion is exactly intersection with one internal open set. -/
theorem trace_iff (a : GroupTopology G t) (r : TraceTopology M t S s) :
    M.mem V s ↔ ∃ U, M.mem U t ∧ ∀ x, M.mem x V ↔ M.mem x S ∧ M.mem x U := by
  constructor
  · intro hv
    obtain ⟨sub,loc⟩ := (r V).mp hv
    obtain ⟨F,hF⟩ := M.cut t (push S (M.env V))
      (fun v => ∀ y, M.mem y (v 1) → M.mem y (v 0) → M.mem y (v 2)) (by sets16410)
    refine ⟨M.sUnion F,a.unions F (fun W h => ((hF W).mp h).1),fun x => ⟨?_,?_⟩⟩
    · intro hx
      obtain ⟨W,hw,xw,q⟩ := loc x hx
      exact ⟨sub x hx,(M.laws.union_spec _ _).mpr ⟨W,(hF W).mpr ⟨hw,q⟩,xw⟩⟩
    · rintro ⟨xs,xu⟩
      obtain ⟨W,wf,xw⟩ := (M.laws.union_spec _ _).mp xu
      exact ((hF W).mp wf).2 x xs xw
  · rintro ⟨U,ht,c⟩
    exact (r V).mpr ⟨fun x hx => ((c x).mp hx).1,
      fun x hx => ⟨U,ht,((c x).mp hx).2,fun y a b => (c y).mpr ⟨a,b⟩⟩⟩

theorem trace_group {D : GroupCode M} (a : GroupTopology G t)
    (h : Restriction G D) (r : TraceTopology M t D.carrier s) : GroupTopology D s := by
  refine ⟨fun V hv => ((r V).mp hv).1, (r _).mpr ⟨?_,?_⟩, (r _).mpr ⟨fun _ x => x,?_⟩,
    ?_,?_,?_,?_⟩
  · exact fun x hx => False.elim (M.laws.empty_spec x hx)
  · exact fun x hx => False.elim (M.laws.empty_spec x hx)
  · exact fun x hx => ⟨_,a.univ,h.sub x hx,fun _ hy _ => hy⟩
  · intro F b
    apply (r _).mpr
    constructor
    · intro x hx
      obtain ⟨U,hu,xu⟩ := (M.laws.union_spec _ _).mp hx
      exact ((r _).mp (b _ hu)).1 _ xu
    · intro x hx
      obtain ⟨U,hu,xu⟩ := (M.laws.union_spec _ _).mp hx
      obtain ⟨W,wt,xw,c⟩ := ((r _).mp (b _ hu)).2 _ xu
      exact ⟨W,wt,xw,fun y hy yw => (M.laws.union_spec _ _).mpr ⟨U,hu,c y hy yw⟩⟩
  · intro A B C ha hb hc
    obtain ⟨asub,al⟩ := (r A).mp ha
    obtain ⟨_,bl⟩ := (r B).mp hb
    refine (r C).mpr ⟨fun z hz => asub _ ((hc _).mp hz).1,?_⟩
    intro x hx
    obtain ⟨xa,xb⟩ := (hc _).mp hx
    obtain ⟨U,hu,xu,p⟩ := al _ xa
    obtain ⟨V,hv,xv,q⟩ := bl _ xb
    obtain ⟨W,c⟩ := meet M U V
    exact ⟨W,a.inter _ _ _ hu hv c,(c _).mpr ⟨xu,xv⟩,fun y hy yw =>
      (hc _).mpr ⟨p _ hy ((c _).mp yw).1,q _ hy ((c _).mp yw).2⟩⟩
  · intro x y hx hy U hu hit
    obtain ⟨A,ha,xy,c⟩ := ((r U).mp hu).2 _ hit
    rw [h.prod _ _ hx hy] at xy
    obtain ⟨V,W,hv,hw,xv,yw,m⟩ := a.mul _ _ (h.sub _ hx) (h.sub _ hy) _ ha xy
    obtain ⟨B,hb,p⟩ := trace_open r hv
    obtain ⟨C,hc,q⟩ := trace_open r hw
    refine ⟨B,C,hb,hc,(p _).mpr ⟨hx,xv⟩,(q _).mpr ⟨hy,yw⟩,?_⟩
    intro z w zb wc
    obtain ⟨hz,zv⟩ := (p _).mp zb
    obtain ⟨hw',ww⟩ := (q _).mp wc
    rw [h.prod _ _ hz hw']
    exact c _ (h.prod _ _ hz hw' ▸ product_mem D hz hw') (m z w zv ww)
  · intro x hx U hu hit
    obtain ⟨A,ha,xi,c⟩ := ((r U).mp hu).2 _ hit
    rw [h.inv _ hx] at xi
    obtain ⟨V,hv,xv,b⟩ := a.inv _ (h.sub _ hx) _ ha xi
    obtain ⟨W,hw,p⟩ := trace_open r hv
    refine ⟨W,hw,(p _).mpr ⟨hx,xv⟩,?_⟩
    intro y yw
    obtain ⟨hy,yv⟩ := (p _).mp yw
    rw [h.inv _ hy]
    exact c _ (h.inv _ hy ▸ inverse_mem D hy) (b y yv)

end IU1796.Ground
