import IU11121RowsDecide
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def IsThreshold (V : ZFCModel.{0}) (r t : V.obj) :=
  ∃ a b, r = V.ordered a b ∧ ∀ z, V.mem z t ↔ Low V a b z

theorem threshold_unique (ha : IsThreshold V r a) (hb : IsThreshold V r b) : a = b := by
  obtain ⟨n,m,rfl,ca⟩ := ha
  obtain ⟨l,j,h,cb⟩ := hb
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
  exact V.laws.ext _ _ fun z => (ca _).trans (cb _).symm

theorem lower_threshold (interval : Interval V.toSets i) (hx : V.mem x i) (hq : V.mem q x)
    (sq : ProdSet V.toSets V.omega V.omega Q) :
    ∃ r t, V.mem r Q ∧ V.mem t i ∧ IsThreshold V r t ∧ V.mem q t ∧ V.sub t x := by
  obtain ⟨o,_,cut⟩ := interval
  obtain ⟨cx,_,xo⟩ := (cut x).mp hx
  obtain ⟨pq,r,mr,qr⟩ := cx.2.1 q hq
  obtain ⟨a,b,ap,bp,rfl⟩ := read_pos (cx.2.1 _ mr).1
  obtain ⟨t,wt⟩ := low_set a b
  have sub : V.sub t x := fun z h =>
    cx.2.2 z _ ((wt z).mp h).1 mr ((wt z).mp h).2
  have mo : V.mem t i := (cut _).mpr ⟨weight_cut bp wt,weight_pos ap bp wt,
    fun z h => xo.1 z (sub z h),fun e => xo.2 (V.laws.ext _ _
      (fun z => ⟨xo.1 _,fun m => sub z (e.symm ▸ m)⟩))⟩
  exact ⟨_,t,(sq _).mpr ⟨_,_,a.num,b.num,rfl⟩,mo,⟨_,_,rfl,wt⟩,(wt _).mpr ⟨pq,qr⟩,sub⟩

theorem query_event (bi : BorelI V.toSets i b)
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q) (q : V.obj) :
    ∃ a, V.mem a b ∧ ∀ x, V.mem x i → (V.mem x a ↔ V.mem q x) := by
  obtain ⟨R,hR⟩ := V.relate V.omega i (push f (V.env q))
    (fun z => ∃ r, V.atPair (z 2) (z 0) r ∧ IsThreshold V r (z 1) ∧ V.mem (z 3) (z 1))
    (by unfold IsThreshold; repeat' first | apply dLow | apply D.some | apply D.both | apply D.atPair | apply D.orderedEq | apply D.every | apply D.iff | apply D.atom)
  obtain ⟨T,hT⟩ := V.relate V.omega b (push R (V.env i))
    (fun z => ∀ x, V.mem x (z 1) ↔ V.mem x (z 3) ∧ ∃ t,
      V.atPair (z 2) (z 0) t ∧ V.sub t x) (by sets16410)
  obtain ⟨o,_,inside⟩ := bi.1
  obtain ⟨g,mg,val⟩ := select hT (by
    intro j mj
    by_cases hit : ∃ t, V.atPair R j t
    · obtain ⟨t,e⟩ := hit
      obtain ⟨_,mt,_,fr,tr,_⟩ := (rel_all hR _ _).mp e
      obtain ⟨u,ru⟩ := ray_at V i t
      obtain ⟨a,da⟩ := difference V.laws i u
      refine ⟨a,bi.2.1.2.2.1 _ _ _ bi.2.1.2.1 (bi.2.2.1 u ⟨t,mt,ru⟩) da,?_⟩
      intro x
      change V.mem x a ↔ V.mem x i ∧ ∃ t, V.atPair R j t ∧ V.sub t x
      rw [da,ru]
      refine and_congr_right fun hx => ?_
      constructor
      · intro no
        refine ⟨t,e,?_⟩
        rcases cut_total ((inside x).mp hx).1 ((inside t).mp mt).1 with sub|sub
        · by_cases eq : x = t
          · subst x; exact sub
          exact (no ⟨hx,sub,eq⟩).elim
        exact sub
      rintro ⟨v,edge,vx⟩ ⟨_,xt,ne⟩
      obtain ⟨_,_,_,fs,vs,_⟩ := (rel_all hR _ _).mp edge
      change IsThreshold V _ t at tr
      change IsThreshold V _ v at vs
      have eq : t = v := threshold_unique tr (((map_at mf fs).symm.trans (map_at mf fr)) ▸ vs)
      subst v
      exact ne (V.laws.ext _ _ (fun z => ⟨xt z,vx z⟩))
    refine ⟨V.empty,sigma_empty bi.2.1,fun x => iff_of_false (V.laws.empty_spec x) ?_⟩
    exact fun ⟨_,t,h,_⟩ => hit ⟨t,h⟩)
  obtain ⟨a,ma,ua⟩ := union_event bi.2.1 mg
  refine ⟨a,ma,?_⟩
  intro x hx
  rw [ua]
  constructor
  · rintro ⟨j,mj,m⟩
    obtain ⟨_,t,e,tx⟩ := (val j mj x).mp m
    obtain ⟨_,_,_,_,_,qt⟩ := (rel_all hR _ _).mp e
    exact tx q qt
  intro h
  obtain ⟨r,t,mr,mt,tr,qt,tx⟩ := lower_threshold bi.1 hx h sq
  obtain ⟨j,mj,rfl⟩ := onto _ mr
  exact ⟨_,mj,(val _ mj x).mpr ⟨hx,t,(rel_all hR _ _).mpr
    ⟨mj,mt,_,(mf.2 _ mj).2,tr,qt⟩,tx⟩⟩

end
end IU11121.Spectra.FreshRows
