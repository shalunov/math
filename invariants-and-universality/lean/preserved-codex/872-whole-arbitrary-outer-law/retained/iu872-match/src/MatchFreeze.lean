import MatchReverse
import MatchPrograms

/-!
Fix one random row, then use internal program numbers for the lower
degrees of its draw. All those degrees have to be avoided simultaneously
by the other row, except those below the given parameter.
-/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I J K D q L b k : V}
set_option maxHeartbeats 2500000

private theorem freeze_point {p : M.El (h.space I h.tape) → Prop}
    (ae : M.AE I (h.space I h.tape) p) : ∃ x, p x := by
  obtain ⟨O,co,hit⟩ := ae _ (h.ind.2 _ h.ind.1)
  apply Classical.byContradiction
  intro none
  apply h.full_too_large I _ O _ co.2
  intro x hx
  exact (hit ⟨x,hx⟩).resolve_left fun px => none ⟨_,px⟩

/-- A full section on K and a full test on J can be met by arrays
agreeing on K. The projection is implemented by the identity injection. -/
private theorem freeze_meet (sj : M.Sub J M.N) (sub : M.Sub K J)
    {p : M.El (h.space K h.tape) → Prop} {r : M.El (h.space J h.tape) → Prop}
    (ap : M.AE K (h.space K h.tape) p) (ar : M.AE J (h.space J h.tape) r) :
    ∃ y z, p y ∧ r z ∧ M.Sub y.val z.val := by
  obtain ⟨e,ie,te⟩ := h.take_identity sub
  obtain ⟨_,fg,eg⟩ := h.take_map ie h.tape
  have sk : M.Sub K M.N := fun _ hk => sj _ (sub _ hk)
  have same (y : M.El (h.space K h.tape)) (z : M.El (h.space J h.tape))
      (yz : M.Takes e y.val z.val) : p y ↔ p (fg.eval z) := by
    have eq : y = fg.eval z := Subtype.ext (h.take_unique ie (h.space_iff.mp y.property)
      (h.space_iff.mp (fg.eval z).property) yz (eg _ _ (fg.rep.2 z)))
    rw [eq]
  have pull := (h.ae_take sk sj ie (p := p) (q := fun z => p (fg.eval z)) same).mp ap
  obtain ⟨z,py,rz⟩ := h.freeze_point (h.ae_meet sj pull ar)
  refine ⟨_,z,py,rz,?_⟩
  intro a ha
  obtain ⟨i,v,hi,_,rfl⟩ := (h.space_iff.mp (fg.eval z).property).1 _ ha
  exact (eg _ _ (fg.rep.2 z) i i ((te _ _).mpr ⟨hi,rfl⟩) v).mp ha

/-- Reading a drawn degree from a single known raw row. -/
private theorem freeze_coordinate (d : h.Degrees D q L) (B : h.ArrayData D q J b)
    (hk : M.E k J) {v : V} (hv : M.E v h.tape) :
    ∃ w, M.E w D ∧ ∀ z : M.El (h.space J h.tape), M.App z.val k v →
      M.App (B.draws.eval z).val k w := by
  obtain ⟨a,ha,ka,_⟩ := B.param.2 _ hk
  obtain ⟨w,hw,_,un⟩ := h.draw_coordinate d.cover ha hv
  refine ⟨w,hw,?_⟩
  intro z kv
  obtain ⟨_,fy,ey⟩ := (B.draw_iff _ _).mp (B.draws.rep.2 z)
  obtain ⟨u,_,ku,_⟩ := fy.2 _ hk
  obtain ⟨t,fl,qt⟩ := ey k hk _ _ _ ka kv ku
  exact un u t fl qt ▸ ku

end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R)
variable {D q L J b j k β : V}
set_option maxHeartbeats 3000000

/-- Avoid all eligible outputs of one partial enumeration at once. An
index with no eligible tape contributes the full test. -/
private theorem freeze_codes (d : z.model.Degrees D q L)
    (B : z.model.ArrayData D q J b)
    (avoid : ∀ c, R c D → ¬ z.ops.App L c β →
      B.Prob (fun y => ∀ w, z.ops.App y.val k w → ¬ z.ops.App L c w))
    {r : V} (un : ∀ n x x', z.ops.App r n x → z.ops.App r n x' → x = x') :
    z.ops.AE J (z.model.space J z.model.tape) fun x => ∀ n : z.ops.El z.ops.N,
      ∀ t c, z.ops.App r n.val t → z.ops.App q t c → ¬ z.ops.App L c β →
      ∀ w, z.ops.App (B.draws.eval x).val k w → ¬ z.ops.App L c w := by
  let X := z.model.space J z.model.tape
  let P := fun (x : z.ops.El X) (n : z.ops.El z.ops.N) =>
    ∀ t c, z.ops.App r n.val t → z.ops.App q t c → ¬ z.ops.App L c β →
      ∀ w, z.ops.App (B.draws.eval x).val k w → ¬ z.ops.App L c w
  have fam : z.ops.Family X z.ops.N P := by
    refine z.model.family_of_formula X z.ops.N
      (fun x n => ∀ t c, z.ops.App r n t → z.ops.App q t c → ¬ z.ops.App L c β →
        ∀ y w, z.ops.App B.draw x y → z.ops.App y k w → ¬ z.ops.App L c w)
      (by zf_form) ?_
    intro x n
    refine ⟨fun f t c nt tc nc w => f t c nt tc nc _ w (B.draws.rep.2 x),?_⟩
    intro f t c nt tc nc y w xy
    rw [z.model.app_unique B.draws xy (B.draws.rep.2 x)]
    exact f t c nt tc nc w
  apply z.dyadic_ae_family B.subset fam
  intro n l hl
  by_cases active : ∃ t c, z.ops.App r n.val t ∧ z.ops.App q t c ∧ ¬ z.ops.App L c β
  · obtain ⟨t,c,nt,tc,nc⟩ := active
    obtain ⟨O,co,hit⟩ := avoid c (z.model.app_mem d.cover.1 tc).2 nc l hl
    refine ⟨O,co,fun x => (hit x).imp_left ?_⟩
    intro good t' c' nt' tc' _
    have et := un _ _ _ nt nt'
    subst t'
    have ec := z.model.app_unique d.cover.1 tc tc'
    subst c'
    exact good
  · exact ⟨_,z.model.empty_cover J l,fun _ => .inl (fun t c nt tc nc =>
      (active ⟨t,c,nt,tc,nc⟩).elim)⟩

/-- Once the first degree is fixed, every tape underneath it occurs
in the actual program relation for a representative of that degree. -/
private theorem freeze_lower (d : z.model.Degrees D q L)
    (B : z.model.ArrayData D q J b)
    (avoid : ∀ c, R c D → ¬ z.ops.App L c β →
      B.Prob (fun y => ∀ w, z.ops.App y.val k w → ¬ z.ops.App L c w))
    {a : V} (ha : R a D) :
    B.Prob fun y => ∀ c, R c D → z.ops.App L c a → ¬ z.ops.App L c β →
      ∀ w, z.ops.App y.val k w → ¬ z.ops.App L c w := by
  obtain ⟨s,hs,qs⟩ := d.cover.2 _ ha
  obtain ⟨r,typed,un,code⟩ := z.model.match_programs hs
  intro l hl
  obtain ⟨O,co,hit⟩ := z.freeze_codes d B avoid un l hl
  refine ⟨O,co,fun x => (hit x).imp_left ?_⟩
  intro all c hc ca nc
  obtain ⟨t,ht,qt⟩ := d.cover.2 _ hc
  obtain ⟨n,nt⟩ := code _ (z.model.partial_tape ht) ((d.order _ _ _ _ qt qs).mp ca)
  exact all ⟨n,(typed _ _ nt).1⟩ t c nt qt nc

/-- Two distinct rows cannot almost surely have a common lower degree
outside the given bound if each such fixed degree is avoided on row k. -/
theorem match_freeze (d : z.model.Degrees D q L) (B : z.model.ArrayData D q J b)
    (hj : R j J) (hk : R k J) (ne : j ≠ k)
    (avoid : ∀ c, R c D → ¬ z.ops.App L c β →
      B.Prob (fun y => ∀ w, z.ops.App y.val k w → ¬ z.ops.App L c w)) :
    ¬ B.Prob (fun y => ∃ c, R c D ∧ ¬ z.ops.App L c β ∧
      (∀ w, z.ops.App y.val j w → z.ops.App L c w) ∧
      (∀ w, z.ops.App y.val k w → z.ops.App L c w)) := by
  intro full
  let P := fun y => ∃ c, z.ops.E c D ∧ ¬ z.ops.App L c β ∧
      (∀ w, z.ops.App y j w → z.ops.App L c w) ∧
      (∀ w, z.ops.App y k w → z.ops.App L c w)
  have cp : z.ops.Internal (z.model.space J D) (fun y => P y.val) :=
    z.model.intro_test _ P (by unfold P; zf_form) (fun _ => Iff.rfl)
  have code := z.model.map_pull (f := B.draws.eval) ⟨B.draw,B.draws.rep⟩ cp
  let I := z.ops.pair j j
  have single {v} (h : R v I) : v = j := (z.model.pair.mp h).elim id id
  have sub : z.ops.Sub I J := fun _ h => (single h).symm ▸ hj
  obtain ⟨K,diff⟩ := z.model.sep J (fun v => ¬ z.ops.E v I) (by zf_form)
  have sk : z.ops.Sub K J := fun _ h => ((diff _).mp h).1
  have jk : R j I := z.model.pair.mpr (.inl rfl)
  have kk : R k K := (diff _).mpr ⟨hk,fun h => ne (single h).symm⟩
  obtain ⟨x,good⟩ := z.model.freeze_point (z.ae_split B.subset sub diff code full)
  have fx := z.model.space_iff.mp x.property
  obtain ⟨v,hv,jv,_⟩ := fx.2 _ jk
  obtain ⟨a,ha,fixed⟩ := z.model.freeze_coordinate d B hj hv
  have lower := z.freeze_lower d B avoid ha
  obtain ⟨y,s,gy,gs,ys⟩ := z.model.freeze_meet B.subset sk good lower
  have fy := z.model.space_iff.mp y.property
  obtain ⟨u,hu,ku,_⟩ := fy.2 _ kk
  obtain ⟨w,fw,xw,yw⟩ := z.model.dyadic_patch sub diff fx fy
  let W : z.ops.El (z.model.space J z.model.tape) := ⟨w,z.model.space_iff.mpr fw⟩
  obtain ⟨c,hc,nc,cj,ck⟩ := gy W xw yw
  obtain ⟨l,_,shared⟩ := z.model.freeze_coordinate d B hk hu
  exact gs c hc (cj a (fixed W (xw _ jv))) nc l (shared s (ys _ ku))
    (ck l (shared W (yw _ ku)))

end ZFAD
end IU872.ZF
