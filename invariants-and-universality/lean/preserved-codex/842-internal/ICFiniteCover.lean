import ICCompletion
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {C K U F n i j k f g t : V}
def finiteUnion (w U a : V) :=
  ∃ n f, N w n ∧ fn f (members n) (members U) ∧ prefixUnion f n a
def compactCover (w C K : V) := sub K C ∧
  ∀ U, (∀ u, e u U → opens w C u) → covers U K →
    ∃ n f, N w n ∧ fn f (members n) (members U) ∧
      ∀ x, e x K → ∃ i b, e i n ∧ G f i b ∧ e x b

namespace ZF
variable (h : ZF z w)
include h

theorem finiteEmpty (U : V) : finiteUnion w U z :=
  ⟨z,z,h.zero,⟨fun _ x => (h.empty _ x).elim,fun _ x => (h.empty _ x).elim⟩,h.prefixZero z⟩

theorem appendGraph {D : V → Prop} (ff : fn f (members i) D) (ij : succ i j)
    (da : D a) : ∃ g, fn g (members j) D ∧
      ∀ k t, G g k t ↔ G f k t ∨ k = i ∧ t = a := by
  have : Nonempty V := ⟨z⟩
  let P := fun k t => G f k t ∨ k = i ∧ t = a
  have ne {k t : V} (kt : G f k t) : k ≠ i := fun eq =>
    h.irreflexive i (eq ▸ (ff.typed kt).1)
  obtain ⟨g,fg,pg⟩ := h.assign j P (by fm) D (by
    intro k kj
    rcases (ij k).mp kj with ki|rfl
    · obtain ⟨t,kt⟩ := ff.val ki
      exact ⟨t,.inl kt,fun _ ku =>
        ff.unique (ku.resolve_right fun a => ne kt a.1) kt ki⟩
    · exact ⟨a,.inr ⟨rfl,rfl⟩,fun _ ku => (ku.resolve_left fun a => ne a rfl).2⟩)
    (fun _ _ _ u => u.elim (fun a => (ff.typed a).2) (fun a => a.2.symm ▸ da))
  refine ⟨g,fg,fun k t => (pg _ _).trans (and_iff_right_of_imp ?_)⟩
  exact fun u => (ij k).mpr (u.imp (fun a => (ff.typed a).1) And.left)

theorem finiteMore (fa : finiteUnion w U a) (bu : e b U) :
    ∃ c, finiteUnion w U c ∧ sub a c ∧ sub b c := by
  obtain ⟨i,f,ni,ff,pa⟩ := fa
  obtain ⟨j,nj,ij⟩ := h.next ni
  obtain ⟨g,fg,pg⟩ := h.appendGraph ff ij bu
  obtain ⟨c,hc⟩ := h.union a b
  refine ⟨c,⟨j,g,nj,fg,?_⟩,fun t ta => (hc t).mpr (.inl ta),
    fun t tb => (hc t).mpr (.inr tb)⟩
  intro t
  rw [hc,pa]
  constructor
  · rintro (⟨k,u,ki,ku,tu⟩|tb)
    · exact ⟨k,u,(ij _).mpr (.inl ki),(pg _ _).mpr (.inl ku),tu⟩
    · exact ⟨i,b,(ij _).mpr (.inr rfl),(pg _ _).mpr (.inr ⟨rfl,rfl⟩),tb⟩
  · rintro ⟨k,u,_,ku,tu⟩
    rcases (pg _ _).mp ku with ku'|⟨_,rfl⟩
    · exact .inl ⟨k,u,(ff.typed ku').1,ku',tu⟩
    · exact .inr tu

theorem finDirected (fa : finiteUnion w U a) (fb : finiteUnion w U b) :
    ∃ c, finiteUnion w U c ∧ sub a c ∧ sub b c := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨n,f,nn,ff,pu⟩ := fb
  let good := fun i => ∃ c, finiteUnion w U c ∧ sub a c ∧
    ∀ j u, e j i → G f j u → sub u c
  have ind := h.induct good (by fm) ⟨a,fa,.refl _,fun _ _ jz => (h.empty _ jz).elim⟩ (by
    rintro i j _ ij ⟨c,fc,ac,hc⟩
    by_cases ins : e i n
    · obtain ⟨b,ib⟩ := ff.val ins
      obtain ⟨d,fd,cd,bd⟩ := h.finiteMore fc (ff.typed ib).2
      refine ⟨d,fd,ac.trans cd,?_⟩
      intro k u kj ku
      rcases (ij _).mp kj with ki|rfl
      · exact (hc _ _ ki ku).trans cd
      · exact ff.unique ib ku ins ▸ bd
    · refine ⟨c,fc,ac,?_⟩
      intro k u kj ku
      exact hc k u (((ij _).mp kj).resolve_right fun eq => ins (eq ▸ (ff.typed ku).1)) ku)
  obtain ⟨c,fc,ac,hc⟩ := ind n nn
  refine ⟨c,fc,ac,?_⟩
  intro t tb
  obtain ⟨j,u,jn,ju,tu⟩ := (pu _).mp tb
  exact hc j u jn ju t tu

omit h in
theorem finOpen (ou : ∀ u, e u U → opens w C u) (fa : finiteUnion w U a) :
    opens w C a := by
  obtain ⟨n,f,_,ff,pu⟩ := fa
  constructor
  · intro t ta
    obtain ⟨_,u,_,ju,tu⟩ := (pu _).mp ta
    exact (ou _ (ff.typed ju).2).1 _ tu
  · intro t ta
    obtain ⟨j,u,jn,ju,tu⟩ := (pu _).mp ta
    obtain ⟨i,ni,p⟩ := (ou _ (ff.typed ju).2).2 t tu
    exact ⟨i,ni,fun s cs d => (pu s).mpr ⟨j,u,jn,ju,p s cs d⟩⟩

theorem compact_iff_finiteCover (cantor : ∀ x, e x C ↔ sub x w) :
    compact w C K ↔ compactCover w C K := by
  have : Nonempty V := ⟨z⟩
  rw [h.compact_iff_directed cantor]
  constructor
  · intro dc
    refine ⟨dc.1,?_⟩
    intro U ou cov
    obtain ⟨p,hp⟩ := h.pow C
    obtain ⟨F,hF⟩ := h.sep p (finiteUnion w U) (by fm)
    have eq (a : V) := (hF a).trans
      (and_iff_right_of_imp fun f => (hp a).mpr (finOpen ou f).1)
    have fd : directed F := by
      refine ⟨⟨z,(eq _).mpr (h.finiteEmpty U)⟩,?_⟩
      intro a b fa fb
      obtain ⟨c,fc,ac,bc⟩ := h.finDirected ((eq a).mp fa) ((eq b).mp fb)
      exact ⟨c,(eq c).mpr fc,ac,bc⟩
    have cf : covers F K := by
      intro t tk
      obtain ⟨b,bu,tb⟩ := cov _ tk
      obtain ⟨c,fc,_,bc⟩ := h.finiteMore (h.finiteEmpty U) bu
      exact ⟨c,(eq c).mpr fc,bc _ tb⟩
    obtain ⟨a,af,ka⟩ := dc.2 F fd (fun _ r => finOpen ou ((eq _).mp r)) cf
    obtain ⟨n,f,nn,ff,pu⟩ := (eq a).mp af
    exact ⟨n,f,nn,ff,fun t tk => (pu t).mp (ka _ tk)⟩
  · rintro ⟨kc,cp⟩
    refine ⟨kc,?_⟩
    intro U du ou cov
    obtain ⟨n,f,nn,ff,cv⟩ := cp U ou cov
    obtain ⟨u,uu⟩ := du.1
    let good := fun i => ∃ c, e c U ∧ ∀ j b, e j i → G f j b → sub b c
    have ind := h.induct good (by fm) ⟨u,uu,fun _ _ jz => (h.empty _ jz).elim⟩ (by
      rintro i j _ ij ⟨a,au,pa⟩
      by_cases ins : e i n
      · obtain ⟨b,ib⟩ := ff.val ins
        obtain ⟨c,cu,ac,bc⟩ := du.2 a b au (ff.typed ib).2
        refine ⟨c,cu,?_⟩
        intro k t kj kt
        rcases (ij _).mp kj with ki|rfl
        · exact (pa _ _ ki kt).trans ac
        · exact ff.unique ib kt ins ▸ bc
      · refine ⟨a,au,?_⟩
        intro k t kj kt
        exact pa k t (((ij _).mp kj).resolve_right fun eq => ins (eq ▸ (ff.typed kt).1)) kt)
    obtain ⟨a,au,pa⟩ := ind n nn
    refine ⟨a,au,?_⟩
    intro x xk
    obtain ⟨i,b,hi,ib,xb⟩ := cv _ xk
    exact pa i b hi ib _ xb
end ZF
end IU842
