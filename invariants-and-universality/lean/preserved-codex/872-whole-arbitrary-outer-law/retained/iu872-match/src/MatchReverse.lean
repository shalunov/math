import MatchSplice
import MatchLaw
import MatchFubini

/-!
The reverse map and its pushforward. For each target test we pass the
good sections through the given law of the old block, checking all
preimages of a degree tuple at once. This avoids choosing representatives
or asking for a section of the old-block map.
-/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I J E K e D q a b c S U T r f : V}
set_option maxHeartbeats 2500000

/-- For fixed old tapes, reindex fresh tapes by the given injection and
assemble a whole target array in the good section. -/
private theorem reverse_take (si : M.Sub I M.N) (sj : M.Sub J M.N)
    (sub : M.Sub E J) (diff : M.Diff J E K) (ie : M.Injects e K I)
    (x : M.El (h.space E h.tape)) (p : M.El (h.space J h.tape) → Prop)
    (full : M.AE K (h.space K h.tape) fun y =>
      ∀ w : M.El (h.space J h.tape), M.Sub x.val w.val → M.Sub y.val w.val → p w) :
    M.AE I (h.space I h.tape) fun z => ∃ w : M.El (h.space J h.tape),
      M.Restriction w.val E x.val ∧
      (∀ j i v, M.App e j i → M.App z.val i v → M.App w.val j v) ∧ p w := by
  let good := fun y : M.El (h.space K h.tape) =>
    ∀ w : M.El (h.space J h.tape), M.Sub x.val w.val → M.Sub y.val w.val → p w
  have sk : M.Sub K M.N := fun j hj => sj _ (((diff _).mp hj).1)
  obtain ⟨_,fg,eg⟩ := h.take_map ie h.tape
  have same (y : M.El (h.space K h.tape)) (z : M.El (h.space I h.tape))
      (yz : M.Takes e y.val z.val) : good y ↔ good (fg.eval z) := by
    have eq : y = fg.eval z := Subtype.ext (h.take_unique ie (h.space_iff.mp y.property)
      (h.space_iff.mp (fg.eval z).property) yz (eg _ _ (fg.rep.2 z)))
    rw [eq]
  have take := (h.ae_take sk si ie (p := good) (q := fun z => good (fg.eval z)) same).mp full
  intro k hk
  obtain ⟨O,co,ok⟩ := take k hk
  refine ⟨O,co,fun z => (ok z).imp_left ?_⟩
  intro gz
  have fx := h.space_iff.mp x.property
  obtain ⟨w,fw,xw,yw⟩ :=
    h.dyadic_patch sub diff fx (h.space_iff.mp (fg.eval z).property)
  refine ⟨⟨w,h.space_iff.mpr fw⟩,?_,?_,gz _ xw yw⟩
  · intro j v
    constructor
    · exact fun xv => ⟨(h.app_mem fx xv).1,xw _ xv⟩
    · rintro ⟨hj,wv⟩
      obtain ⟨u,_,xu,_⟩ := fx.2 _ hj
      obtain rfl := h.app_unique fw wv (xw _ xu : M.App w j u)
      exact xu
  · intro j i v ji iv
    exact yw _ ((eg _ _ (fg.rep.2 z) _ _ ji _).mpr iv)

/-- The condition that every preimage is good is itself an internal test.
The empty fiber satisfies it as well. -/
private theorem reverse_fiber (C : h.ArrayData D q E c) (u : M.Ultra S U)
    (fr : M.IsFun r S (h.space E D)) (pr : M.Push S (h.space E D) U r C.law)
    {p : M.El S → Prop} (cp : M.Internal S p)
    (full : C.Prob fun v => ∀ s : M.El S, M.App r s.val v.val → p s) : M.Mass S U p := by
  let good := fun v : M.El (h.space E D) => ∀ s : M.El S, M.App r s.val v.val → p s
  have code : M.Internal (h.space E D) good := by
    obtain ⟨Y,rep⟩ := cp
    refine h.intro_test _ (fun v => ∀ s, M.App r s v → M.E s Y) (by zf_form) ?_
    intro v
    constructor
    · exact fun t s sv => (rep.2 s).mp (t _ sv)
    · intro t s sv
      let a : M.El S := ⟨s,(h.app_mem fr sv).1⟩
      exact (rep.2 a).mpr (t a sv)
  have pull := h.map_pull (f := fr.eval) ⟨r,fr.rep⟩ code
  have eq := (h.push_iff (h.law_typed C.full) fr.rep).mp pr _ code
  exact (h.mass_ultra u).mono _ _ pull cp (fun s t => t s (fr.rep.2 s))
    (eq.mpr ((C.exact_mass code).mp full))

/-- Transfer a single internal test with full sections to the ordered
product. The compatibility used here is the equation of actual draws. -/
private theorem reverse_sections (A : h.ArrayData D q I a)
    (B : h.ArrayData D q J b) (C : h.ArrayData D q E c) (u : M.Ultra S U)
    (sub : M.Sub E J) (diff : M.Diff J E K) (ie : M.Injects e K I)
    (fr : M.IsFun r S (h.space E D)) (pr : M.Push S (h.space E D) U r C.law)
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (couple : ∀ s x y z v x₀ w, M.App f (M.op s x) y → M.App A.draw z x → M.App r s v →
      M.Draws E q c x₀ v → M.IsFun w J h.tape → M.Restriction w E x₀ →
      (∀ j i t, M.App e j i → M.App z i t → M.App w j t) → M.App B.draw w y)
    {p : M.El (h.space J D) → Prop} (cp : M.Internal _ p)
    (full : M.AE E (h.space E h.tape) fun x => M.AE K (h.space K h.tape) fun y =>
      ∀ w : M.El (h.space J h.tape), M.Sub x.val w.val → M.Sub y.val w.val → p (B.draws.eval w)) :
    M.Mass S U fun s => M.Mass (h.space I D) A.law fun x => p (ff.eval (h.pack s x)) := by
  have pull := h.map_pull (f := ff.eval) ⟨f,ff.rep⟩ cp
  refine h.reverse_fiber C u fr pr (h.sections A.law pull) ?_
  intro k hk
  obtain ⟨O,co,ok⟩ := full k hk
  refine ⟨O,co,fun x₀ => (ok x₀).imp_left ?_⟩
  intro good s sv
  have take := h.reverse_take A.subset B.subset sub diff ie x₀
    (fun w => p (B.draws.eval w)) good
  apply (A.exact_mass (h.inner_section pull s)).mp
  intro n hn
  obtain ⟨Z,cz,hit⟩ := take n hn
  refine ⟨Z,cz,fun z => (hit z).imp_left ?_⟩
  rintro ⟨w,restrict,rows,pw⟩
  have old := ((C.draw_iff _ _).mp (C.draws.rep.2 x₀)).2.2
  have val := couple _ _ _ _ _ _ _ (ff.rep.2 (h.pack s (A.draws.eval z)))
    (A.draws.rep.2 z) sv old (h.space_iff.mp w.property) restrict rows
  have eq := (B.draws.rep.iff_app w (ff.eval (h.pack s (A.draws.eval z)))).mp val
  exact (congrArg p eq).mpr pw

/-- Two complementary pullbacks cannot both have full product mass.
Only properness and finite intersections of the input law are needed. -/
private theorem reverse_exclusive (A : h.ArrayData D q I a) (u : M.Ultra S U)
    {p : M.El (h.prod S (h.space I D)) → Prop}
    (pos : h.TensorMass S (h.space I D) U A.law p)
    (neg : h.TensorMass S (h.space I D) U A.law (fun x => ¬ p x)) : False := by
  obtain ⟨X,hX,rx⟩ := pos
  obtain ⟨Y,hY,ry⟩ := neg
  obtain ⟨Z,hZ,ez⟩ := u.meet _ _ hX hY
  obtain ⟨s,hs⟩ := u.proper _ hZ
  let t : M.El S := ⟨s,u.typed _ hZ _ hs⟩
  obtain ⟨G,hG,rg⟩ := (rx.2 t).mp (((ez _).mp hs).1)
  obtain ⟨H,hH,rh⟩ := (ry.2 t).mp (((ez _).mp hs).2)
  obtain ⟨C,hC,ec⟩ := h.law_meet A.subset A.draws A.full hG hH
  obtain ⟨x,hx⟩ := h.law_proper A.full hC
  obtain ⟨xg,xh⟩ := (ec _).mp hx
  let d : M.El (h.space I D) := ⟨x,rg.1 _ xg⟩
  exact ((rh.2 d).mp xh) ((rg.2 d).mp xg)

private theorem reverse_decide (B : h.ArrayData D q J b) (dec : B.ZeroOne)
    {p : M.El (h.space J D) → Prop} (cp : M.Internal _ p) :
    M.Mass _ B.law p ∨ M.Mass _ B.law (fun x => ¬ p x) := by
  obtain ⟨X,r⟩ := cp
  rcases dec _ r.1 with hx|⟨Y,hy,ey⟩
  · exact .inl ⟨X,hx,r⟩
  · refine .inr ⟨Y,hy,fun _ e => ((ey _).mp e).1,?_⟩
    intro x
    exact (ey _).trans ((and_iff_right x.property).trans (not_congr (r.2 x)))

end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R)
variable {D q L I a J b S U T : V}
set_option maxHeartbeats 3000000

/-- The matching graph pulls back every full test of the entire target
array. This direction needs neither law to decide events. -/
theorem match_preserve (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T) :
    z.model.ObjectRight S U D q I a J b →
      ∃ f, ∃ ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D),
        ∀ p, z.ops.Internal (z.model.space J D) p → z.ops.Mass _ B.law p →
          z.ops.Mass (z.model.prod S (z.model.space I D)) T (fun x => p (ff.eval x)) := by
  rintro ⟨E,K,e,c,W,sub,diff,ie,bd,hc,rc,sw,r,fr,pr⟩
  obtain ⟨C⟩ := z.model.array_data z.rounds d.cover (fun j hj => B.subset _ (sub j hj)) hc
  have eq := z.model.sample_unique sw C.sample
  subst W
  obtain ⟨f,ff,couple⟩ := z.model.match_splice_coupling d A B sub diff ie bd rc fr
  refine ⟨f,ff,?_⟩
  intro p cp mass
  have code := z.model.map_pull (f := B.draws.eval) ⟨B.draw,B.draws.rep⟩ cp
  have sections := z.ae_split B.subset sub diff code ((B.exact_mass cp).mpr mass)
  have pull := z.model.map_pull (f := ff.eval) ⟨f,ff.rep⟩ cp
  exact (z.model.tensor_mass t pull).mpr
    (z.model.reverse_sections A B C u sub diff ie fr pr ff couple cp sections)

/-- The matching data supply one internal graph for all tests. The target
zero-one law turns preservation of full tests into equality of laws. -/
theorem match_reverse (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T) (dec : B.ZeroOne) :
    z.model.ObjectRight S U D q I a J b →
      z.ops.RK (z.model.prod S (z.model.space I D)) (z.model.space J D) T B.law := by
  intro right
  obtain ⟨f,ff,good⟩ := z.match_preserve d A B u t right
  refine (z.model.tensor_rk_iff t (z.model.law_typed B.full)).mpr
    ⟨ff.eval,⟨f,ff.rep⟩,?_⟩
  have pull (p : z.ops.El (z.model.space J D) → Prop) (cp : z.ops.Internal _ p)
      (mass : z.ops.Mass _ B.law p) :
      z.model.TensorMass S (z.model.space I D) U A.law (fun x => p (ff.eval x)) := by
    have input := z.model.map_pull (f := ff.eval) ⟨f,ff.rep⟩ cp
    exact (z.model.tensor_mass t input).mp (good p cp mass)
  intro p cp
  refine ⟨?_,pull p cp⟩
  intro pos
  rcases z.model.reverse_decide B dec cp with yes|no
  · exact yes
  · have neg := pull _ (z.model.test_not cp) no
    exact (z.model.reverse_exclusive A u (p := fun x => p (ff.eval x)) pos neg).elim

end ZFAD
end IU872.ZF
