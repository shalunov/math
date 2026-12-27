import IU846BorelRow

/-! Uniqueness of both probability graphs and existence of represented
inputs. A point law is represented by the point law at a chosen tape,
using Borel lower and upper sandwiches for each event. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.DiagProb
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K P Q u v : M}

theorem binaryLawUnique (h : d.Inputs K)
    (p : d.prob d.Y P) (q : d.prob d.Y Q) (bp : twoValued d P) (bq : twoValued d Q)
    (same : ∀ A, IU841.sub A d.Y → (ap P A d.I ↔ ap Q A d.I)) : P = Q := by
  have eq {A r t : M} (ar : ap P A r) (at' : ap Q A t) : r = t := by
    have e := same _ (apTyped p.1.1.1 ar).1
    rcases bp _ _ ar with rfl|rfl
    · rcases bq _ _ at' with rfl|rfl
      · rfl
      exact apUnique p.1.1 ar (e.mpr at')
    exact apUnique q.1.1 (e.mp ar) at'
  apply graphExt h.zf p.1.1.1 q.1.1.1
  intro A r
  constructor
  · intro ar
    obtain ⟨_,_,at'⟩ := Data.finite.val (d := d) q.1 (apTyped p.1.1.1 ar).1
    exact (eq ar at').symm ▸ at'
  intro at'
  obtain ⟨_,_,ar⟩ := Data.finite.val (d := d) p.1 (apTyped q.1.1.1 at').1
  exact eq ar at' ▸ ar

theorem namedLaws (s : Setting d) (q : DegreeMap d) :
    (∃! P, MartinLaw d P) ∧ (∃! Q, BaireLaw d Q) := by
  obtain ⟨_,h⟩ := s.inputs
  obtain ⟨P,p⟩ := Laws.martinProbability s q
  obtain ⟨Q,b⟩ := Laws.baireProbability s q
  exact ⟨⟨P,p,fun _ t => binaryLawUnique h t.1 p.1 t.2.1 p.2.1
    (fun _ a => (t.2.2 _ a).trans (p.2.2 _ a).symm)⟩,
    ⟨Q,b,fun _ t => binaryLawUnique h t.1 b.1 t.2.1 b.2.1
      (fun _ a => (t.2.2 _ a).trans (b.2.2 _ a).symm)⟩⟩

theorem sumExists (h : d.Inputs K) (nu : d.num u) (nv : d.num v) :
    ∃! s, d.plus u v s := by
  obtain ⟨a,ma,_⟩ := matchExists h nu
  obtain ⟨b,mb,_⟩ := matchExists h nv
  let A : Money h.zf := ⟨a,ma.2.1⟩
  let B : Money h.zf := ⟨b,mb.2.1⟩
  obtain ⟨s,ms,_⟩ := matchBack h (A+B).ok
  have uv := (matchPlus h ma mb ms).mpr (IU842.Mass.sum A B)
  exact ⟨s,uv,fun _ t => plusUnique h t uv⟩

theorem representedExists (s : Setting d) :
    ∃ N, d.prob d.Y N ∧ d.represented N := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨K,h⟩ := s.inputs
  obtain ⟨y,yy⟩ := h.nonemptyY
  obtain ⟨t,ty⟩ := (h.fibers _ yy).1
  have tc := (apTyped h.quotientMap.1 ty).1
  obtain ⟨p,pp,bp,ep⟩ := indicator s (P := E y) (by fm)
    (fun _ _ => ⟨y,yy,fun _ _ _ => Iff.rfl⟩)
  obtain ⟨r,lr,ri,e⟩ := (addition h).dirac t tc _ h.unitCode.1
  have z := zf822 h.zf
  obtain ⟨U,eu⟩ := (zf842 h.zf).sep d.C (fun x => ¬ x = t) (by fm)
  have ou : openCantor U := by
    refine ⟨fun _ p => (binary822 h _).mpr ((eu _).mp ((memDef _ _).mp p)).1,?_⟩
    intro x xu
    obtain ⟨xc,ne⟩ := (eu _).mp ((memDef _ _).mp xu)
    by_contra fail
    apply ne
    apply SplitProof.binary_ext z ((binary822 h _).mpr xc) ((binary822 h _).mpr tc)
    intro i ni b
    obtain ⟨j,ij⟩ := zf_succ z i
    have ag : DiagProb.agrees t x j := by
      by_contra a
      apply fail
      refine ⟨j,ni.succ z ij,?_⟩
      intro v bv vx
      exact (memDef _ _).mpr ((eu _).mpr ⟨(binary822 h _).mp bv,fun eq => a (eq ▸ vx)⟩)
    exact (ag i ij.self b).symm
  have bu := ou.borel z
  obtain ⟨D,bd,ed⟩ := zf_borel_complement z bu
  have singleton (x : M) : E x D ↔ x = t := by
    have u := ed x
    simp only [memDef,binary822 h] at u
    refine u.trans ⟨?_,?_⟩
    · exact fun a => Classical.byContradiction fun ne => a.2 ((eu _).mpr ⟨a.1,ne⟩)
    rintro rfl
    exact ⟨tc,fun tU => ((eu _).mp tU).2 rfl⟩
  refine ⟨p,pp,pp.1,r,lr,?_⟩
  intro A v pa
  by_cases ya : E y A
  · obtain rfl := apUnique pp.1.1 pa ((ep _ (apTyped pp.1.1.1 pa).1).mpr ya)
    obtain ⟨w,⟨_,rw⟩,_⟩ := lr.1.2 D ((bor822 h _).mp bd)
    obtain rfl := (e _ _ rw).1 ((singleton _).mpr rfl)
    exact ⟨D,d.C,rw,ri,fun _ xd => (singleton _).mp xd ▸ ⟨y,ty,ya⟩,
      fun _ _ tx _ => (apTyped h.quotientMap.1 tx).1⟩
  obtain rfl := (bp _ _ pa).resolve_right (fun vI =>
    ya ((ep _ (apTyped pp.1.1.1 pa).1).mp (vI ▸ pa)))
  obtain ⟨w,⟨_,rw⟩,_⟩ := lr.1.2 U ((bor822 h _).mp bu)
  obtain rfl := (e _ _ rw).2 (fun tU => ((eu _).mp tU).2 rfl)
  refine ⟨d.z,U,lr.2.1,rw,fun _ a => ((h.zf.empty _).mp a).elim,?_⟩
  intro x b xb ba
  refine (eu _).mpr ⟨(apTyped h.quotientMap.1 xb).1,?_⟩
  rintro rfl
  exact ya (apUnique h.quotientMap xb ty ▸ ba)

end IU846
