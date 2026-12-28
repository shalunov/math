import PointHostLaws1636

/-! A graph embedding, uniformly valid on a Boolean piece, yields a
literal IU.Model1636.Hosts.Semi.Embeds on that piece. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {q p : A} {M N : Hosts.Semi A} {X G J T L : Name A}

def MapsMul {V : Ultra A} (L X Y T G : Obj V) :=
  Inj L X Y ∧ PreservesOp L T G

theorem SectionName.maps_mul (l x y t g : Name A) :
    Local (fun V => MapsMul (obj V l) (obj V x) (obj V y) (obj V t) (obj V g)) := by
  unfold MapsMul PreservesOp
  exact ((raw l).injective (raw x) (raw y)).and
    (Local.all fun a => Local.all fun b => Local.all fun c =>
      Local.all fun d => Local.all fun e => Local.all fun f =>
        ((raw t).app (raw a) (raw b) (raw c)).imp (((raw l).edge (raw a) (raw d)).imp
          (((raw l).edge (raw b) (raw e)).imp (((raw l).edge (raw c) (raw f)).imp
            ((raw g).app (raw d) (raw e) (raw f))))))

theorem CodedSemi.lift_map (m : CodedSemi N p X G J) (s : q ≤ p) (l : M.Laws q)
    (a : ∀ V : Ultra A, V.holds q →
      MapsMul (obj V L) (obj V (pointSet M)) (obj V X) (obj V T) (obj V G)) :
    ∃ f : Hosts.Point A → Hosts.Point A, ∀ (x : Hosts.Point A) (V : Ultra A),
      V.holds q → V.holds (M.carrier x) →
      ∃ y, Edge (obj V L) (pt V x) y ∧ Edge (obj V J) y (pt V (f x)) := by
  have each (x : Hosts.Point A) : ∃ w : Hosts.Point A, ∀ V : Ultra A,
      V.holds q → V.holds (M.carrier x) →
      ∃ y, Edge (obj V L) (pt V x) y ∧ Edge (obj V J) y (pt V w) := by
    let P (V : Ultra A) (z : Obj V) := ∃ y, Edge (obj V L) (pt V x) y ∧ Edge (obj V J) y z
    have b (z : Name A) : Local (fun V => P V (obj V z)) := by
      unfold P
      open SectionName in
        exact Local.ex fun y => ((raw L).edge (raw (addr x)) (raw y)).and
          ((raw J).edge (raw y) (raw z))
    obtain ⟨z,hz⟩ := Local.select (S := P) b
    obtain ⟨w,hw⟩ := local_address z
    refine ⟨w,fun V v hx => ?_⟩
    have j := (m.legal V (V.up s v)).2.2
    obtain ⟨y,hy,ey⟩ := (a V v).1.1.value ((has_point l v x).mpr hx)
    obtain ⟨c,_,ec⟩ := j.1.value hy
    obtain ⟨d,ed,ez⟩ := hz V ⟨c,y,ey,ec⟩
    have e : obj V z = pt V w := (eq_obj V).mpr (V.up hw (j.1.bounds ez).2)
    exact ⟨d,ed,e ▸ ez⟩
  choose f hf using each
  exact ⟨f,hf⟩

theorem CodedSemi.embedding (m : CodedSemi N p X G J) (s : q ≤ p) (l : M.Laws q)
    (t : ∀ V : Ultra A, V.holds q → PointModel M V (obj V (pointSet M)) (obj V T))
    (a : ∀ V : Ultra A, V.holds q →
      MapsMul (obj V L) (obj V (pointSet M)) (obj V X) (obj V T) (obj V G)) :
    ∃ f, M.Embeds N q f := by
  obtain ⟨f,h⟩ := m.lift_map s l a
  have typed (V : Ultra A) (v : V.holds q) (x) (hx : V.holds (M.carrier x)) :
      V.holds (N.carrier (f x)) := by
    obtain ⟨b,eb,fb⟩ := h x V v hx
    exact (m.carrier _ _).mpr ⟨V.up s v,b,((a V v).1.1.bounds eb).2,fb⟩
  refine ⟨f,?_,?_,?_⟩
  · intro r hr x hx
    exact detected fun V v => typed V (V.up hr v) x (V.up hx v)
  · intro r hr x y hx hy
    have iff (V : Ultra A) (v : V.holds r) :
        pt V x = pt V y ↔ pt V (f x) = pt V (f y) := by
      have u := V.up hr v
      obtain ⟨b,eb,fb⟩ := h x V u (V.up hx v)
      obtain ⟨c,ec,fc⟩ := h y V u (V.up hy v)
      have j := (m.legal V (V.up s u)).2.2
      have i := (a V u).1
      constructor
      · intro e
        rw [e] at eb
        rw [i.1.unique eb ec] at fb
        exact j.1.unique fb fc
      · intro e
        rw [e] at fb
        rw [j.2 _ (j.1.bounds fb).1 _ (j.1.bounds fc).1 _ fb fc] at eb
        exact i.2 _ (i.1.bounds eb).1 _ (i.1.bounds ec).1 _ eb ec
    exact ⟨fun e => detected fun V v => (pt_eq ..).mp ((iff V v).mp ((pt_eq ..).mpr (V.up e v))),
      fun e => detected fun V v => (pt_eq ..).mp ((iff V v).mpr ((pt_eq ..).mpr (V.up e v)))⟩
  · intro r hr x y hx hy
    refine detected fun V v => (pt_eq ..).mp ?_
    have u := V.up hr v
    have b := V.up hx v
    have c := V.up hy v
    obtain ⟨i,ei,fi⟩ := h x V u b
    obtain ⟨j,ej,fj⟩ := h y V u c
    obtain ⟨k,ek,fk⟩ := h _ V u (has_mul l u b c)
    have prod := (a V u).2 _ _ _ _ _ _ ((t V u).at_point x y b c) ei ej ek
    obtain ⟨w,ew,fw⟩ := m.product (typed V u x b) (typed V u y c) fi fj
    have host := m.legal V (V.up s u)
    rw [Arr.unique host.1 prod ew] at fk
    exact host.2.2.1.unique fk fw
end IU.Model1636.Extension
