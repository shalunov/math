import CrossOrdinal
/-! Actual assignment graphs, finite hands, finite stems and dense
triples are hereditarily countable in their own model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {x y t : M.obj} {A : Stock M}

theorem single_count (M : ZFCModel.{0}) (x : M.obj) : Count M (M.singleton x) := by
  have e (y) (h : M.mem y (M.singleton x)) : y = x :=
    ((M.laws.pair_spec _ _ _).mp h).elim id id
  exact split_count (i := x) (fun _ _ a b _ => (e _ a).trans (e _ b).symm)

theorem hc_pair (hx : HC M x) (hy : HC M y) : HC M (M.pair x y) := by
  obtain ⟨B,c,b⟩ := count_union (single_count M x) (single_count M y)
  refine .node _ (trans (sub_bound ?_) c) ?_
  · intro z hz
    apply (b z).mpr
    rcases (M.laws.pair_spec _ _ _).mp hz with rfl|rfl
    · exact .inl ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
    · exact .inr ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  · intro z hz
    exact ((M.laws.pair_spec _ _ _).mp hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

theorem hc_ordered (hx : HC M x) (hy : HC M y) : HC M (M.ordered x y) :=
  hc_pair (hc_pair hx hx) (hc_pair hx hy)

theorem finite_count (h : FiniteSet M x) : Count M x := by
  obtain ⟨n,hn,k⟩ := h
  exact trans (small_of_equinum k) (sub_bound (M.omega_ord.1 _ hn))

theorem hc_second (w : WellFounded M.mem) (a : M.mem t A.Q) : HC M t := by
  obtain ⟨s,H,l,rfl⟩ := split_stock A a
  obtain ⟨b,c⟩ := (A.stemsets _).mp l.1
  obtain ⟨u,v⟩ := (A.handsets _).mp l.2.1
  have o := hc_transitive w (M.refl_bound _) M.omega_ord
  refine hc_ordered (.node _ (finite_count c) ?_)
    (.node _ (finite_count v) (fun _ h => hc_real w (u _ h)))
  intro z hz
  obtain ⟨i,k,d,f,hi,hk,hd,hf,rfl⟩ := (A.table _).mp (b _ hz)
  exact hc_ordered (hc_sub o (M.omega_ord.1 _ hi)) (hc_ordered (hc_sub o (M.omega_ord.1 _ hk))
    (hc_ordered (hc_real w hd) (hc_real w hf)))

theorem hc_assignment (w : WellFounded M.mem) (h : Valid M t) : HC M t := by
  obtain ⟨D,c,_,m⟩ := asMap h
  obtain ⟨R,r⟩ := M.relate t D (M.env D)
    (fun s => ∃ y, s 0 = M.ordered (s 1) y) (by int16410)
  change M.Rel t D R (fun z x => ∃ y, z = M.ordered x y) at r
  refine .node _ (trans (disjoint_codes r ?_ ?_) c) ?_
  · intro z hz
    obtain ⟨x,hx,eq⟩ := m.1 _ hz
    exact ⟨_,hx,_,eq⟩
  · rintro _ _ x u v _ ⟨y,rfl⟩ ⟨z,rfl⟩
    exact congrArg (M.ordered x) (h.2.1 _ _ _ u v)
  · intro z hz
    obtain ⟨a,b,ha,hb,rfl⟩ := h.1 _ hz
    exact hc_ordered (hc_real w ha) (hc_real w hb)

theorem hc_triple (w : WellFounded M.mem) (h : Triple A t) : HC M t := by
  obtain ⟨p,q,hp,hq,_,rfl⟩ := h
  exact hc_ordered (hc_assignment w hp) (hc_second (A := A) w hq)

theorem collapsed_conditions (e : Elementary M V) (w : WellFounded V.mem)
    (h : Triple A t) : e.ordinalImage w t = collapse (e.founded w) t ∧
      collapse w (e.j t) = collapse (e.founded w) t :=
  ⟨e.agree_hc w (hc_triple (e.founded w) h),e.collapse_hc w (hc_triple (e.founded w) h)⟩

end IU13B2.Dyadic.Cross
