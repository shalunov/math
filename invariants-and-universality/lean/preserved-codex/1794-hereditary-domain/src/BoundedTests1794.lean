import GraphTests1794

/-! Only quantification over the members of a named set is needed for
the graph predicates. Bind one name reached through an actual edge. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {T S : Obj.{u}} {f h : Env.{u} → Prop}

omit [PartialOrder P] in
theorem Test.congr (hf : Test V C g T k f) (eq : ∀ v, f v ↔ h v) : Test V C g T k h :=
  (funext fun x => propext (eq x)) ▸ hf

theorem put_congr {v w : Env.{u}} (u : ∀ i, (v i).Equiv (w i)) (j : ℕ)
    (ex : x.Equiv y) (i : ℕ) : (put v j x i).Equiv (put w j y i) := by
  unfold put
  split
  · exact ex
  · exact u i

namespace Bound
variable (l : Bound V C R g e k T S)
include l

theorem orTest (hf : Test V C g T k f) (hh : Test V C g T k h) :
    Test V C g T k (fun v => f v ∨ h v) := by
  classical
  exact (l.notTest (l.andTest (l.notTest hf) (l.notTest hh))).congr
    (fun v => by simp only [not_and_or,not_not])

theorem impTest (hf : Test V C g T k f) (hh : Test V C g T k h) :
    Test V C g T k (fun v => f v → h v) :=
  (l.orTest (l.notTest hf) hh).congr fun _ => or_iff_not_imp_left.trans (by rw [not_not])

theorem someTest (i j : ℕ) (hf : Test V C g T k f) :
    Test V C g T k (fun v => ∃ x ∈ v i, f (put v j x)) := by
  obtain ⟨sf,F,df,ef,rf⟩ := hf
  refine ⟨fun v w h => exists_congr fun x => and_congr (PSet.Mem.congr_right (h i))
    (sf _ _ (put_congr h j (.refl x))),
    fun v p => ∃ x ∈ T, Refines C R (v i) x p ∧
      ∃ q ∈ C, pairSet p q ∈ R ∧ F (put v j x) q,?_,?_,?_⟩
  · intro X v hv p hp
    apply Formula.some (.param l.t)
    apply Formula.conj
    · unfold Refines
      apply Formula.some (.param l.c)
      exact .conj (.mem (.pair (.lift .here) .here) (.lift (.lift (hv i))))
        (.mem (.pair (.lift (.lift hp)) .here) (.param l.r))
    · apply Formula.some (.param l.c)
      refine .conj (.mem (.pair (.lift (.lift hp)) .here) (.param l.r)) ?_
      refine df _ (fun t : (X × Obj.{u}) × Obj.{u} => put (v t.1.1) j t.1.2) ?_ _ .here
      intro n
      by_cases he : n = j
      · simpa only [put,ite_eq_left he] using
          (show Term V (fun t : (X × Obj.{u}) × Obj.{u} => t.1.2) from .lift .here)
      · simpa only [put,ite_eq_right he] using Term.lift (Term.lift (hv n))
  · rintro v p q ep ⟨x,hx,⟨r,hr,ex,pr⟩,s,hs,ps,fs⟩
    exact ⟨_,hx,⟨_,hr,ex,(PSet.Mem.congr_left (pairSet_congr ep (.refl _))).mp pr⟩,
      _,hs,(PSet.Mem.congr_left (pairSet_congr ep (.refl _))).mp ps,fs⟩
  · intro v hv
    have ev (x : Obj.{u}) (hx : x ∈ T) (nx : IsName C x) :
        f (put (values C g v) j (evalAt C g x)) ↔ ∃ p, k p ∈ g ∧ F (put v j x) (k p) := by
      have valid : Valid T C (put v j x) := by
        intro n
        unfold put
        split
        · exact ⟨hx,nx⟩
        · exact hv n
      refine (sf _ _ ?_).trans (rf _ valid)
      intro n
      unfold values put
      split <;> exact .refl _
    constructor
    · rintro ⟨y,hy,fy⟩
      obtain ⟨x,p,hp,hpg,he,ey⟩ := (eval_edge _ _ _ _).mp hy
      have hx := pair_down l.tr (hv i).1 he
      obtain ⟨q,hq,fq⟩ := (ev x hx (child (hv i).2 he)).mp
        ((sf _ _ (put_congr (fun _ => .refl _) j ey)).mp fy)
      obtain ⟨r,er⟩ := (l.o.carrier _).mp hp
      obtain ⟨s,hs,sr,sq⟩ := l.directed ((PSet.Mem.congr_left er).mp hpg) hq
      exact ⟨_,hs,_,hx,⟨_,hp,he,(PSet.Mem.congr_left (pairSet_congr (.refl _) er)).mpr
        ((l.o.order _ _).mpr sr)⟩,_,l.o.inside _,(l.o.order _ _).mpr sq,fq⟩
    · rintro ⟨s,hs,x,hx,⟨p,hp,he,sp⟩,q,hq,sq,fq⟩
      obtain ⟨r,er⟩ := (l.o.carrier _).mp hq
      exact ⟨_,(eval_edge _ _ _ _).mpr ⟨_,_,hp,l.gen.2.2.1 _ hs _ hp sp,he,.refl _⟩,
        (ev _ hx (child (hv i).2 he)).mpr ⟨r,(PSet.Mem.congr_left er).mp
          (l.gen.2.2.1 _ hs _ hq sq),ef _ _ _ er fq⟩⟩

theorem allTest (i j : ℕ) (hf : Test V C g T k f) :
    Test V C g T k (fun v => ∀ x ∈ v i, f (put v j x)) := by
  apply (l.notTest (l.someTest i j (l.notTest hf))).congr
  intro v
  simp only [not_exists,not_and,not_not]

end Bound
end IU1794.Extension.Internal.Ordinary.Total
end
