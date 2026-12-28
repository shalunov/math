import ChartLocal1636

/-! Uniform chart selection and simultaneous factorization of a family
of arbitrary internal tables. No assumption of measurable targets. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {P S C B a d K J T : Obj U}

def TableAt {V : Ultra A} (I K t : Obj V) :=
  ∃ Y, FunctionSet Y I K ∧ Arr t Y (reals V)

def LabelsAt {V : Ultra A} (I c K t l : Obj V) :=
  ∃ X Y G, c = opair X (opair Y G) ∧ Arr l (product I K) (reals V) ∧
    ∀ w, Arr w I K → DecodesAt I X t G l w

theorem SectionName.labels_at {I C K T L : ∀ V : Ultra A, Obj V}
    (i : SectionName I) (c : SectionName C) (k : SectionName K)
    (t : SectionName T) (l : SectionName L) :
    Local (fun V => LabelsAt (I V) (C V) (K V) (T V) (L V)) := by
  unfold LabelsAt
  exact Local.ex fun x => Local.ex fun y => Local.ex fun g =>
    (c.equal ((raw x).ordered ((raw y).ordered (raw g)))).and
      ((l.arrow (i.cart k) re).and (Local.all fun w =>
        ((raw w).arrow i k).imp (i.decodes (raw x) t (raw g) l (raw w))))

theorem UniformOperation.charts {I c : Obj U} (u : UniformOperation I c)
    (p : PositiveArities P) (h : I ∈ P) : ∃ m, ChartData I c m := by
  obtain ⟨n,hn,rfl⟩ := (p _).mp h
  obtain ⟨X,Y,F,r,x,_,f,_⟩ := u
  obtain ⟨G,H,b⟩ := presentation x (finite_numbering U n hn)
  obtain ⟨R,g,k⟩ := b.conjugate f
  exact ⟨_,X,Y,F,r,G,H,R,rfl,b,g,k⟩

theorem UniformOperation.factor {I c t : Obj U} (u : UniformOperation I c)
    (j : Inj J K (reals U)) (h : TableAt I K t) : ∃ l, LabelsAt I c K t l := by
  obtain ⟨X,Y,G,r,_,_,_,f⟩ := u
  obtain ⟨Z,z,q⟩ := h
  obtain ⟨l,hl,dec⟩ := f K J j Z z t q
  exact ⟨l,X,Y,G,r,hl,fun w hw => dec w ((z w).mpr hw)⟩

def ChartFamily {V : Ultra A} (S a d : Obj V) :=
  ∃ M F, Arr F S M ∧ ∀ s i c m, Edge a s i → Edge d s c → Edge F s m → ChartData i c m

def FactorsTogether {V : Ultra A} (S a d : Obj V) :=
  ∀ K J, Inj J K (reals V) → ∀ B T, Arr T S B →
    (∀ s i t, Edge a s i → Edge T s t → TableAt i K t) →
    ∃ D F, Arr F S D ∧ ∀ s i c t l, Edge a s i → Edge d s c → Edge T s t →
      Edge F s l → LabelsAt i c K t l

theorem internal_charts (p : PositiveArities P) (ar : Arr a S P) (f : Arr d S C)
    (ok : ∀ s i c, Edge a s i → Edge d s c → UniformOperation i c) :
    ChartFamily S a d := by
  obtain ⟨r,rfl⟩ := onto U a
  obtain ⟨g,rfl⟩ := onto U d
  let Q (V : Ultra A) (s m : Obj V) :=
    ∃ i c, Edge (obj V r) s i ∧ Edge (obj V g) s c ∧ ChartData i c m
  have l (s m : Name A) : Local (fun V => Q V (obj V s) (obj V m)) := by
    unfold Q
    open SectionName in
      exact Local.ex fun i => Local.ex fun c => ((raw r).edge (raw s) (raw i)).and
        (((raw g).edge (raw s) (raw c)).and ((raw i).charted (raw c) (raw m)))
  have e (s) (hs : s ∈ S) : ∃ m, Q U s m := by
    obtain ⟨i,hi,ei⟩ := ar.value hs
    obtain ⟨c,_,ec⟩ := f.value hs
    obtain ⟨m,hm⟩ := (ok s i c ei ec).charts p hi
    exact ⟨m,i,c,ei,ec,hm⟩
  obtain ⟨M,F,b,h⟩ := Local.choose_graph (Q := Q) l U S e
  refine ⟨M,F,b,fun s i c m ei ec em => ?_⟩
  obtain ⟨j,z,ej,ez,hm⟩ := h s m em
  rw [ar.unique ei ej,f.unique ec ez];exact hm

theorem internal_labels (ar : Arr a S P) (f : Arr d S C)
    (ok : ∀ s i c, Edge a s i → Edge d s c → UniformOperation i c) :
    FactorsTogether S a d := by
  intro K J j B T ht target
  obtain ⟨r,rfl⟩ := onto U a
  obtain ⟨g,rfl⟩ := onto U d
  obtain ⟨b,rfl⟩ := onto U T
  obtain ⟨k,rfl⟩ := onto U K
  let Q (V : Ultra A) (s l : Obj V) := ∃ i c t,
    Edge (obj V r) s i ∧ Edge (obj V g) s c ∧ Edge (obj V b) s t ∧ LabelsAt i c (obj V k) t l
  have hl (s l : Name A) : Local (fun V => Q V (obj V s) (obj V l)) := by
    unfold Q
    open SectionName in
      exact Local.ex fun i => Local.ex fun c => Local.ex fun t =>
        ((raw r).edge (raw s) (raw i)).and (((raw g).edge (raw s) (raw c)).and
          (((raw b).edge (raw s) (raw t)).and
            ((raw i).labels_at (raw c) (raw k) (raw t) (raw l))))
  have e (s) (hs : s ∈ S) : ∃ l, Q U s l := by
    obtain ⟨i,_,ei⟩ := ar.value hs
    obtain ⟨c,_,ec⟩ := f.value hs
    obtain ⟨t,_,et⟩ := ht.value hs
    obtain ⟨l,h⟩ := (ok s i c ei ec).factor j (target s i t ei et)
    exact ⟨l,i,c,t,ei,ec,et,h⟩
  obtain ⟨D,F,af,h⟩ := Local.choose_graph (Q := Q) hl U S e
  refine ⟨D,F,af,fun s i c t l ei ec et el => ?_⟩
  obtain ⟨w,z,v,ew,ez,ev,lab⟩ := h s l el
  rw [ar.unique ei ew,f.unique ec ez,ht.unique et ev];exact lab
end IU.Model1636.Extension
