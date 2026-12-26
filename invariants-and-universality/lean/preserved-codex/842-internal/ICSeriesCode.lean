import ICExhaust
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l m f g p q u v t s r A C D H K : V} {X : V → Prop}

namespace ZF
variable (h : ZF z w)
include h
theorem functionsNamed {Y : V → Prop} (nx : named X) (ny : named Y) :
    named (fun f => fn f X Y) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,ha⟩ := nx
  obtain ⟨b,hb⟩ := ny
  have hx : X = members a := funext fun t => propext (ha t).symm
  have hy : Y = members b := funext fun t => propext (hb t).symm
  subst X; subst Y
  obtain ⟨p,hp⟩ := h.product a b
  obtain ⟨r,hr⟩ := h.pow p
  obtain ⟨s,hs⟩ := h.sep r (fun f => fn f (members a) (members b)) (by fm)
  exact ⟨s,fun f => (hs _).trans (and_iff_right_of_imp fun ff =>
    (hr _).mpr fun t tf => (hp _).mpr (ff.1 _ tf))⟩

theorem codedByBits (cantor : ∀ x, e x C ↔ sub x w) (nx : named X)
    (P : V → V → Prop) (d : D₂ P)
    (dist : ∀ x y, X x → X y → (∀ i, N w i → (P x i ↔ P y i)) → x = y) :
    coded C X := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨A,hA⟩ := nx
  obtain ⟨T,_,pt⟩ := h.relSet A w P d
  let Q := fun x a => ∀ i, e i a ↔ N w i ∧ G T x i
  obtain ⟨f,ff,pf⟩ := h.assignOn (show named X from ⟨A,hA⟩) Q (by fm) (members C) (by
    intro x _
    obtain ⟨b,hb⟩ := h.sep w (G T x) (by fm)
    exact ⟨b,hb,fun _ d => h.ext fun t => (d t).trans (hb t).symm⟩)
    (fun _ _ _ q => (cantor _).mpr fun _ u => ((q _).mp u).1)
  have read {x a : V} (xa : G f x a) (i : V) (ni : N w i) : e i a ↔ P x i := by
    have hx := (hA _).mpr (ff.typed xa).1
    rw [((pf _ _).mp xa).2 i,pt]
    exact ⟨fun p => p.2.2.2,fun p => ⟨ni,hx,ni,p⟩⟩
  exact ⟨f,ff,fun x y _ xa ya => dist x y (ff.typed xa).1 (ff.typed ya).1
    fun i ni => (read xa i ni).symm.trans (read ya i ni)⟩

theorem codedSequence (cantor : ∀ x, e x C ↔ sub x w) (nx : named X) (c : coded C X) :
    coded C (fun f => fn f (N w) X) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,ig,_⟩ := h.opNatPair
  obtain ⟨k,ik⟩ := c
  let P := fun f l => ∃ i j a b, link g i j l ∧ G f i a ∧ G k a b ∧ e j b
  have spec {f i j l a b : V} (ff : fn f (N w) X) (li : link g i j l)
      (ia : G f i a) (ab : G k a b) : P f l ↔ e j b := by
    refine ⟨?_,fun jb => ⟨i,j,a,b,li,ia,ab,jb⟩⟩
    rintro ⟨u,v,x,y,lu,ux,xy,vy⟩
    obtain ⟨ui,vj⟩ := linkInjective ig lu li
    subst u; subst v
    have xa := ff.unique ux ia (ff.typed ia).1
    subst x
    exact ik.1.unique xy ab (ik.1.typed ab).1 ▸ vy
  refine h.codedByBits cantor (h.functionsNamed (.ofSet w) nx) P (by fm) ?_
  intro f t ff ft eq
  apply h.fnExt ff ft
  intro i a ia
  have ni := (ff.typed ia).1
  obtain ⟨b,ib⟩ := ft.val ni
  obtain ⟨u,au⟩ := ik.1.val (ff.typed ia).2
  obtain ⟨v,bv⟩ := ik.1.val (ft.typed ib).2
  have uv : u = v := by
    apply h.ext
    intro j
    by_cases nj : N w j
    · obtain ⟨l,li⟩ := h.linkExists ig ni nj
      exact (spec ff li ia au).symm.trans ((eq _ (linkNat ig li)).trans (spec ft li ib bv))
    · exact iff_of_false (fun ju => nj ((cantor _).mp (ik.1.typed au).2 j ju))
        (fun jv => nj ((cantor _).mp (ik.1.typed bv).2 j jv))
  subst v
  exact ik.2 _ _ _ bv au ▸ ib

theorem uniformInner (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (ff : fn f (N w) (allY C)) :
    ∃ g, fn g (N w) (bor w C) ∧
      ∀ i a b, G f i a → G g i b → sub b a ∧ ∃ r, brackets m a r ∧ G m b r := by
  have : Nonempty V := ⟨z⟩
  let F := fun g => fn g (N w) (compact w C)
  obtain ⟨Y,hY⟩ := h.functionsNamed (.ofSet w) (h.compactSet C)
  have code := h.codedSequence cantor (h.compactSet C) (h.compactCoded cantor)
  let P := fun i g => ∃ a b r, G f i a ∧ unionSeq w g b ∧ sub b a ∧ brackets m a r ∧ G m b r
  obtain ⟨R,_,pR⟩ := h.relSet w Y P (by fm)
  obtain ⟨v,fv,pv⟩ := h.choiceCoded ad cantor code R (by
    intro i ni
    obtain ⟨a,ia⟩ := ff.val ni
    obtain ⟨r,br⟩ := h.rawBrackets ad cantor lm (ff.typed ia).2
    obtain ⟨g,b,fg,ub,ba,bm⟩ := h.exhaust ad cantor lm br
    exact ⟨g,fg,(pR _ _).mpr ⟨ni,(hY _).mpr fg,a,b,r,ia,ub,ba,br,bm⟩⟩)
  have prop {i t : V} (it : G v i t) : P i t := ((pR _ _).mp (pv _ _ it)).2.2
  obtain ⟨g,fg,pg⟩ := h.assign w (fun i b => ∃ t, G v i t ∧ unionSeq w t b) (by fm)
    (bor w C) (by
      intro i ni
      obtain ⟨t,it⟩ := fv.val ni
      obtain ⟨_,b,_,_,ub,_⟩ := prop it
      refine ⟨b,⟨t,it,ub⟩,?_⟩
      rintro a ⟨u,iu,ua⟩
      rw [fv.unique iu it ni] at ua
      exact h.seqUnionUnique ua ub) (by
      rintro i b _ ⟨t,it,ub⟩
      obtain ⟨_,a,_,_,ua,_,_,am⟩ := prop it
      exact h.seqUnionUnique ua ub ▸ (lm.1.typed am).1)
  refine ⟨g,fg,?_⟩
  intro i a b ia ib
  obtain ⟨ni,t,it,ub⟩ := (pg _ _).mp ib
  obtain ⟨c,d,r,ic,ud,dc,br,dm⟩ := prop it
  rw [← ff.unique ic ia ni,← h.seqUnionUnique ud ub]
  exact ⟨dc,r,br,dm⟩
end ZF
end IU842
