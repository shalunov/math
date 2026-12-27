import MatchPrograms
import MatchDiffuse
import MatchBits

/-! A lower cone at a fixed oracle is null for a random input coordinate.
Transfer two concrete target tests along every realizing map. -/
namespace IU872.ZF
universe u
variable {V : Type u} {R : V → V → Prop}

namespace ZFAD
variable (z : ZFAD R) {D q L I a J b S U T f K i j j' v : V}

/-- Simultaneous avoidance of the partial graphs generated from a fixed
oracle. Each code names at most one graph, and the code relation is
a set of the structure, even when its natural numbers are nonstandard. -/
theorem avoid_oracle (si : z.ops.Sub I z.ops.N) (hi : R i I) (hv : R v z.model.tape) :
    z.ops.AE I (z.model.space I z.model.tape)
      (fun x => ∀ t, z.ops.App x.val i t → ¬ z.model.TuringLe t v) := by
  obtain ⟨r,typed,unique,all⟩ := z.model.match_programs hv
  let X := z.model.space I z.model.tape
  let p := fun (x : z.ops.El X) (n : z.ops.El z.ops.N) =>
    ∀ t, z.ops.App r n.val t → ¬ z.ops.App x.val i t
  have fam : z.ops.Family X z.ops.N p :=
    z.model.family_of_formula X z.ops.N
      (fun x n => ∀ t, z.ops.App r n t → ¬ z.ops.App x i t)
      (by zf_form) (fun _ _ => Iff.rfl)
  have each (n : z.ops.El z.ops.N) : z.ops.AE I X (fun x => p x n) := by
    intro k hk
    by_cases ex : ∃ t, R t z.model.tape ∧ z.ops.App r n.val t
    · obtain ⟨t,ht,rt⟩ := ex
      obtain ⟨O,co,ok⟩ := z.model.match_diffuse si hi ht k hk
      exact ⟨O,co,fun x => (ok x).imp_left fun no u ru xu => no (unique _ _ _ ru rt ▸ xu)⟩
    · refine ⟨_,z.model.empty_cover I k,fun x => .inl ?_⟩
      intro t rt xt
      exact ex ⟨t,(z.model.app_mem (z.model.space_iff.mp x.property) xt).2,rt⟩
  intro k hk
  obtain ⟨O,co,ok⟩ := z.dyadic_ae_family si fam each k hk
  refine ⟨O,co,fun x => (ok x).imp_left ?_⟩
  intro good t xt le
  have ht := (z.model.app_mem (z.model.space_iff.mp x.property) xt).2
  obtain ⟨n,rt⟩ := all t (z.model.partial_tape ht) le
  exact good ⟨n,(typed _ _ rt).1⟩ t rt xt

end ZFAD

namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a J b : V}
variable (A : h.ArrayData D q I a)

/-- The single incidence event of Law872, with its two quantifiers
over all internal positions. -/
def Recorded (J S U L f K : V) :=
  M.Mass S U (fun s => A.Prob (fun d => ∀ i : M.El I, ∀ j : M.El J,
    M.App K i.val j.val ↔ M.ComputesAt L f (M.op s.val d.val) i.val j.val))

theorem recorded_unique {S U L f K H : V} (u : M.Ultra S U)
    (sk : M.Sub K (h.prod I J)) (sh : M.Sub H (h.prod I J))
    (rk : A.Recorded J S U L f K) (rh : A.Recorded J S U L f H) : K = H := by
  obtain ⟨C,c,rc⟩ := rk
  obtain ⟨F,ff,rf⟩ := rh
  obtain ⟨G,g,gg⟩ := u.meet _ _ c ff
  obtain ⟨s,gs⟩ := u.proper _ g
  let t : M.El S := ⟨s,u.typed _ g _ gs⟩
  have k := (rc.2 t).mp (((gg _).mp gs).1)
  have v := (rf.2 t).mp (((gg _).mp gs).2)
  obtain ⟨O,co,w⟩ := h.ae_meet A.subset k v _ (h.ind.2 _ h.ind.1)
  have ex : ∃ z, M.E z (h.space I h.tape) ∧ ¬ M.E z O := by
    apply Classical.byContradiction
    intro no
    exact h.full_too_large I _ O (fun z hz =>
      Classical.byContradiction (fun zo => no ⟨z,hz,zo⟩)) co.2
  obtain ⟨z,hz,zo⟩ := ex
  obtain ⟨a,b⟩ := (w ⟨z,hz⟩).resolve_right zo
  apply h.ext
  intro p
  by_cases e : M.E p (h.prod I J)
  · obtain ⟨i,j,hi,hj,rfl⟩ := h.prod_iff.mp e
    exact (a ⟨i,hi⟩ ⟨j,hj⟩).trans (b ⟨i,hi⟩ ⟨j,hj⟩).symm
  · exact ⟨fun v => (e (sk _ v)).elim,fun v => (e (sh _ v)).elim⟩

end Ops.Model.ArrayData

namespace ZFAD
variable (z : ZFAD R) {D q L I a J b S U T f K i j j' v : V}
set_option maxHeartbeats 2000000

/-- Every recorded input forces an actual target test. On a full target
event there is a common lower degree for the marked outputs. It is above
the input parameter and escapes any prescribed fixed lower cone. -/
theorem forced_lower (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (pf : z.ops.Push (z.model.prod S (z.model.space I D)) (z.model.space J D) T f B.law)
    (recorded : A.Recorded J S U L f K)
    {r α β : V} (hi : R i I) (ar : z.ops.App a i r)
    (qr : z.ops.App q r α) (qv : z.ops.App q v β) :
    B.Prob (fun y => ∃ c, R c D ∧ z.ops.App L α c ∧ ¬ z.ops.App L c β ∧
      ∀ j, R j J → z.ops.App K i j → ∀ w, z.ops.App y.val j w → z.ops.App L c w) := by
  let Y := z.model.space J D
  let p := fun y : z.ops.El Y => ∃ c, R c D ∧ z.ops.App L α c ∧ ¬ z.ops.App L c β ∧
    ∀ j, R j J → z.ops.App K i j → ∀ w, z.ops.App y.val j w → z.ops.App L c w
  have cp : z.ops.Internal Y p := z.model.intro_test Y
    (fun y => ∃ c, z.ops.E c D ∧ z.ops.App L α c ∧ ¬ z.ops.App L c β ∧
      ∀ j, z.ops.E j J → z.ops.App K i j → ∀ w, z.ops.App y j w → z.ops.App L c w)
    (by zf_form) (fun _ => Iff.rfl)
  have pull := z.model.map_pull (f := ff.eval) ⟨f,ff.rep⟩ cp
  have sections := z.model.sections A.law pull
  obtain ⟨C,c,rep⟩ := recorded
  refine (B.exact_mass cp).mpr (((z.model.push_iff (z.model.law_typed B.full) ff.rep).mp pf _ cp).mp
    ((z.model.tensor_mass t pull).mpr ((z.model.mass_ultra u).mono _ _ ⟨C,rep⟩ sections ?_ ⟨C,c,rep⟩)))
  intro s inc
  refine (A.exact_mass (z.model.inner_section pull s)).mp ?_
  have hv := (z.model.app_mem d.cover.1 qv).1
  intro k hk
  obtain ⟨O,co,ok⟩ := z.model.ae_meet A.subset inc (z.avoid_oracle A.subset hi hv) _ hk
  refine ⟨O,co,fun x => (ok x).imp_left ?_⟩
  rintro ⟨table,avoid⟩
  let input := A.draws.eval x
  have a' := (A.draw_iff _ _).mp (A.draws.rep.2 x)
  obtain ⟨w,hw,xw,_⟩ := a'.1.2 _ hi
  obtain ⟨c,hc,ic,_⟩ := a'.2.1.2 _ hi
  obtain ⟨l,flat,ql⟩ := a'.2.2 _ hi _ _ _ ar xw ic
  obtain ⟨rl,wl⟩ := z.model.join_proj (z.model.app_mem d.cover.1 qr).1 hw
    (z.model.app_mem d.cover.1 ql).1 flat
  refine ⟨c,hc,(d.order _ _ _ _ qr ql).mpr rl,?_,?_⟩
  · intro le
    exact avoid _ xw (z.model.turing_trans wl ((d.order _ _ _ _ ql qv).mp le))
  · intro j hj ij b jb
    exact (z.model.incidence_iff ff (ff.rep.2 (z.model.pack s input)) ic jb).mp
      ((table ⟨i,hi⟩ ⟨j,hj⟩).mp ij)

end ZFAD
end IU872.ZF
