import GroundDecision1794

/-! Atomic reflection for every hereditary name in the chosen ground,
including arbitrary sets of ordered edges. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {T S : Obj.{u}} {m n : Name B}

namespace Bound
variable (l : Bound V C R g e k T S)
include l

set_option maxHeartbeats 1200000 in
theorem sub_truth (hm : Principal e m) (hn : Principal e n)
    (ha : pack e k m ∈ T) (hb : pack e k n ∈ T) :
    selected e k g (sub m n) ↔
      ∀ i : m.idx, selected e k g (m.weight i) → selected e k g (mem (m.item i) n) := by
  constructor
  · rintro ⟨p,hp,h⟩ i hi
    obtain ⟨q,hq,le⟩ := (l.hit_inf _ _).mpr ⟨⟨p,hp,h⟩,hi⟩
    exact ⟨q,hq,le.trans (le_himp_iff.mp (iInf_le _ i))⟩
  intro hi
  have hc := l.c
  have hr := l.r
  have ht := l.t
  have hs := l.s
  have h₁ := l.d.trans ht ha
  have h₂ := l.d.trans ht hb
  have fm : Formula V (Failure T C R S (pack e k m) (pack e k n)) := by
    unfold Failure Possible Rel tag3
    ground_formula
  rcases l.toContext.decide _ fm with ⟨p,hp,x,_,v,_,hx,hv,h⟩|⟨p,hp,h⟩
  · obtain ⟨i,t,ht',et⟩ := (pack_mem _ _ _ _).mp hx
    obtain ⟨ex,ev⟩ := groundPair_inj et
    have hpt := (l.o.order p t).mp ((PSet.Mem.congr_left (pairSet_congr (.refl _) ev)).mp hv)
    obtain ⟨q,hq,hq'⟩ := hi i ⟨_,hp,(e.mono hpt).trans_eq ht'⟩
    obtain ⟨s,_,sp,sq⟩ := l.directed hp hq
    obtain ⟨j,u,us,hu⟩ := pick_sup (fun j => n.weight j ⊓ beq (m.item i) (n.item j))
      ((e.mono sq).trans hq')
    obtain ⟨y,hy,w,hw,f,le,rel⟩ := (l.possible (principal_at hm i).2 hn
      (child_mem l.tr ha hm i) hb u).mpr ⟨j,hu.trans inf_le_left,hu.trans inf_le_right⟩
    exact (h _ (l.o.inside u) ((l.o.order _ _).mpr (us.trans sp))
      ⟨_,hy,_,hw,f,le,rel.move ex.symm (.refl _) (.refl _)⟩).elim
  · refine ⟨p,hp,le_iInf fun i => le_himp_iff.mpr (refine_iff.mpr ?_)⟩
    intro q hq hle
    obtain ⟨v,hv⟩ := (principal_at hm i).1
    have hqv := (l.o.order q v).mpr (l.ref _ _ (hle.trans_eq hv.symm))
    by_contra hn'
    refine h _ hq ⟨_,child_mem l.tr ha hm i,_,l.o.inside v,
      (pack_mem _ _ _ _).mpr ⟨i,v,hv,.refl _⟩,hqv,?_⟩
    rintro z hz hzq ⟨y,hy,w,hw,hy',hzw,hr'⟩
    obtain ⟨s,es⟩ := (l.o.carrier _).mp hz
    have hsq := (l.o.order s q).mp ((PSet.Mem.congr_left (pairSet_congr es (.refl _))).mp hzq)
    have hsw := (PSet.Mem.congr_left (pairSet_congr es (.refl _))).mp hzw
    obtain ⟨j,hu,hu'⟩ := (l.possible (principal_at hm i).2 hn
      (child_mem l.tr ha hm i) hb s).mp ⟨_,hy,_,hw,hy',hsw,hr'.move (.refl _) (.refl _) es⟩
    exact hn' ⟨_,hsq,le_iSup_of_le j (le_inf hu hu')⟩

theorem atom (hm : Principal e m) (hn : Principal e n)
    (ha : pack e k m ∈ T) (hb : pack e k n ∈ T) :
    selected e k g (beq m n) ↔ (interpret e k g m).Equiv (interpret e k g n) := by
  induction m generalizing n with
  | sup I f w ih =>
    let m := Name.sup I f w
    have left (i : m.idx) : selected e k g (mem (m.item i) n) ↔
        interpret e k g (m.item i) ∈ interpret e k g n := by
      rw [l.witness (principal_at hm i).2 hn (child_mem l.tr ha hm i) hb,interpret_mem]
      exact exists_congr fun j => and_congr_right fun _ => ih i (principal_at hm i).2
        (principal_at hn j).2 (child_mem l.tr ha hm i) (child_mem l.tr hb hn j)
    have right (j : n.idx) : selected e k g (mem (n.item j) m) ↔
        interpret e k g (n.item j) ∈ interpret e k g m := by
      rw [l.witness (principal_at hn j).2 hm (child_mem l.tr hb hn j) ha,interpret_mem]
      refine exists_congr fun i => and_congr_right fun _ => ?_
      rw [beq_symm]
      exact (ih i (principal_at hm i).2 (principal_at hn j).2 (child_mem l.tr ha hm i)
        (child_mem l.tr hb hn j)).trans ⟨PSet.Equiv.symm,PSet.Equiv.symm⟩
    rw [beq_iff,l.hit_inf,l.sub_truth hm hn ha hb,l.sub_truth hn hm hb ha]
    constructor
    · rintro ⟨hl,hr⟩
      apply PSet.Mem.ext
      intro z
      constructor
      · intro hz
        obtain ⟨i,hi,ez⟩ := (interpret_mem _ _ _ _ _).mp hz
        exact (PSet.Mem.congr_left ez).mpr ((left i).mp (hl _ hi))
      · intro hz
        obtain ⟨j,hj,ez⟩ := (interpret_mem _ _ _ _ _).mp hz
        exact (PSet.Mem.congr_left ez).mpr ((right j).mp (hr _ hj))
    · intro he
      exact ⟨fun i hi => (left i).mpr ((PSet.Mem.congr_right he).mp
        ((interpret_mem _ _ _ _ _).mpr ⟨i,hi,.refl _⟩)),fun j hj =>
        (right j).mpr ((PSet.Mem.congr_right he).mpr
          ((interpret_mem _ _ _ _ _).mpr ⟨j,hj,.refl _⟩))⟩

theorem atom_mem (hm : Principal e m) (hn : Principal e n)
    (ha : pack e k m ∈ T) (hb : pack e k n ∈ T) :
    selected e k g (mem m n) ↔ interpret e k g m ∈ interpret e k g n := by
  rw [l.witness hm hn ha hb,interpret_mem]
  exact exists_congr fun i => and_congr_right fun _ =>
    l.atom hm (principal_at hn i).2 ha (child_mem l.tr hb hn i)

end Bound
namespace Context
variable (l : Context V C R g e k)
include l

theorem atoms (hm : GroundTree e k V m) (hn : GroundTree e k V n) :
    (selected e k g (beq m n) ↔ (interpret e k g m).Equiv (interpret e k g n)) ∧
    (selected e k g (mem m n) ↔ interpret e k g m ∈ interpret e k g n) := by
  obtain ⟨_,_,b,ha,hb⟩ := l.bound hm.2 hn.2
  exact ⟨b.atom hm.1 hn.1 ha hb,b.atom_mem hm.1 hn.1 ha hb⟩

theorem set_atoms (ha : a ∈ V) (na : IsName C a) (hb : b ∈ V) (nb : IsName C b) :
    (selected e k g (beq (tree e k a) (tree e k b)) ↔ (evalAt C g a).Equiv (evalAt C g b)) ∧
    (selected e k g (mem (tree e k a) (tree e k b)) ↔ evalAt C g a ∈ evalAt C g b) := by
  have x := value_tree l.o l.ref l.gen na
  have y := value_tree l.o l.ref l.gen nb
  obtain ⟨eq,h⟩ := l.atoms (ground_tree l.o l.ref ha na) (ground_tree l.o l.ref hb nb)
  exact ⟨eq.trans ⟨fun v => x.symm.trans (v.trans y),fun v => x.trans (v.trans y.symm)⟩,
    h.trans ((PSet.Mem.congr_left x).trans (PSet.Mem.congr_right y))⟩

end Context
end IU1794.Extension.Internal.Ordinary.Total
end
