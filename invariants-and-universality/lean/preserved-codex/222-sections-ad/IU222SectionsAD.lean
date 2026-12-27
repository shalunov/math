import IU222Pad
/- Transport null events in both directions between an internally numbered
row family and an internal tape. An empty family is treated directly.
For a complementary split use the same numbering on both factors. The
mask of occupied retained sites commutes with the original splice. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Dyadic
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
variable {I J U e : M.obj}

theorem sample_null (ad : AD M) (h : Numbered M I e) {P : M.obj → Prop}
    (p : Region M (fun x => P (sample I e x))) :
    Null M I P ↔ Vanishes (fun x => P (sample I e x)) := by
  refine ⟨fun r k => pull_cover h (r k),fun v => ?_⟩
  by_cases ne : ∃ z, M.mem z I
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨E,g,u⟩ := conull_of_thin (P:=fun x => ¬P (sample I e x)) ad
      (fun x => (p x).neg) (fun k => (v k).sub (fun _ => not_not.mp))
    obtain ⟨B,s,b,q⟩ := fair_sites I e g
    apply Null.subset (E:=fun r => ∃ x, sample I e x = r ∧ AllOpen B x)
    · intro k
      obtain ⟨d,t,a,r⟩ := payments ad b k
      obtain ⟨C,L,W,c,w,l⟩ := reserve a r
      obtain ⟨A,D,V,F,T,X,o,f,m⟩ := assemble h hz s a c w l
      exact ⟨A,D,V,F,T,X,o,f,fun _ hr ⟨x,y,t⟩ => m _ hr ⟨x,y,t _⟩⟩
    intro r hr y
    obtain ⟨x,rfl⟩ := sample_onto h hr
    refine ⟨x,rfl,?_⟩
    apply byContradiction; intro l
    obtain ⟨t,r,g⟩ := q x l
    exact u t g (r.symm ▸ y)
  have eq : I=M.empty := M.ext _ _ (fun z =>
    ⟨fun w => (ne ⟨z,w⟩).elim,fun w => (M.empty_spec _ w).elim⟩)
  subst I
  obtain ⟨E,b,r⟩ := v 1
  obtain ⟨x,u⟩ := full_escape b
  exact Null.subset (typical_all (M:=M) (I:=M.empty) (E:=fun _ => True)
    (fun _ _ => trivial)) (fun t ht a => (u (r x
      ((congrArg P (rows_eq ht (sample_rows _ e x) (fun i w => (M.empty_spec _ w).elim))).mp a))).elim)

theorem sub_numbered (h : Numbered M I e) (j : M.sub J I) : Numbered M J e :=
  ⟨fun i a => h.1 i (j i a),fun i w a b => h.2 i w (j i a) (j w b)⟩

theorem section_event (I J U E : M.obj) :
    D (base M) (fun r => Typical M U (fun t => M.mem (splice M I J r t) E)) := by
  apply d_typical (R:=fun r t => M.mem (splice M I J r t) E) (V.const _)
  exact (d_splice (V.const _) (V.const _) (V.root M).up (V.last _)).mem (V.const _)

end IU222FO.Dyadic

namespace IU222FO
open IU222FO.Dyadic
universe u
set_option autoImplicit false

theorem sections_of_ad (M : IU823FO.Model.{u}) (ad : IU823FO.AD M) : IU222FO.Sections M := by
  rintro I J U ⟨e,h⟩ j c E
  have num : Numbered M I e := h
  have sub : M.sub U I := fun i a => ((c _).mp a).1
  let P := fun x => ¬M.mem (sample I e x) E
  have p : Region M P := fun x => ((sampleD x I e).mem (V.const _)).neg
  let T := fun r t => M.mem (splice M I J r t) E
  have eq (x : Real M) :
      Typical M U (T (sample J e x)) ↔
        Vanishes (fun y => P (IU222FO.Dyadic.mix (Used M J e) x y)) := by
    have a : Region M (fun y => ¬T (sample J e x) (sample U e y)) :=
      fun y => ((d_splice (V.const _) (V.const _) (V.const _) (sampleD y U e)).mem
        (V.const _)).neg
    unfold P
    simp only [sample_mix num j c]
    exact sample_null ad (sub_numbered num sub) (P:=fun t => ¬T (sample J e x) t) a
  have q : Region M (fun x => ¬Typical M U (T (sample J e x))) :=
    fun x => (section_def (usedD J e) p x).neg.congr (fun t => not_congr (eq _).symm)
  refine (sample_null ad num (P:=fun r => ¬M.mem r E) p).trans ?_
  refine (real_sections ad (usedD J e) p).trans ?_
  apply Iff.trans _ (sample_null ad (sub_numbered num j)
    (P:=fun r => ¬Typical M U (T r)) q).symm
  simp only [eq]

end IU222FO
