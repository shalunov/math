import IU885Chart

/-! Internal images of cylinders and Borel sets, with all unions indexed
by functions in the original structure. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {c f D S A B X Y T U F G r s x y n i : M}

theorem map845 (h : IU845.MapOn A B F) : MapOn F A B := by
  refine ⟨h.1,fun i t => (h.2 i t).exists,fun i j k e u => ?_⟩
  obtain ⟨_,_,a,_,p⟩ := h.1 _ (edge_iff.mp e)
  obtain ⟨rfl,_⟩ := op_inj (op_spec.mp p)
  exact (h.2 _ a).unique e u

theorem image_unique (h : Image f A X) (k : Image f A Y) : X = Y :=
  ZF.ext fun x => (h x).trans (k x).symm

theorem BinaryChart.image_carrier (g : BinaryChart c f) : Image f (power ωₘ) c := by
  intro s
  exact ⟨fun t => by
    obtain ⟨x,e⟩ := g.bij.2.2 _ t
    exact ⟨x,(g.bij.1.val e).1,e⟩,fun ⟨_,_,e⟩ => (g.bij.1.val e).2⟩

theorem BinaryChart.in_carrier (g : BinaryChart c f) (h : Image f A X) :
    IU822Internal.DiagProb.cantorSubset X := by
  intro s t
  obtain ⟨_,_,e⟩ := (h _).mp t
  exact (g.carrier _).mp (g.bij.1.val e).2

theorem BinaryChart.cylinder_image (g : BinaryChart c f) (e : edge f r s) (hn : n ∈ₘ ωₘ)
    (a : IU845.Cylinder (power ωₘ) n r A) (u : Image f A X) : cylinder X s n := by
  intro y
  constructor
  · intro t
    obtain ⟨x,m,j⟩ := (u _).mp t
    exact ⟨g.in_carrier u _ t,(g.match_iff j e hn).mp (fun i h => (((a _).mp m).2 i h).symm)⟩
  · rintro ⟨t,k⟩
    obtain ⟨x,j⟩ := g.bij.2.2 _ ((g.carrier _).mpr t)
    exact (u _).mpr ⟨x,(a x).mpr ⟨(g.bij.1.val j).1,fun i h => ((g.match_iff j e hn).mpr k i h).symm⟩,j⟩

def Linked (F f i X : M) := ∃ A, edge F i A ∧ Image f A X

theorem linked_unique (h : MapOn F ωₘ S) (a : Linked F f i X) (b : Linked F f i Y) : X = Y := by
  obtain ⟨A,e,p⟩ := a
  obtain ⟨B,k,q⟩ := b
  obtain rfl := h.2.2 _ _ _ e k
  exact image_unique p q

theorem images_sequence (h : MapOn F ωₘ S)
    (t : ∀ A, A ∈ₘ S → ∃ X, X ∈ₘ D ∧ Image f A X) :
    ∃ G, MapOn G ωₘ D ∧ ∀ i X, edge G i X ↔ Linked F f i X := by
  obtain ⟨G,j,k⟩ := graph_of (a:=ωₘ) (b:=D) (Linked F f) (by iu884_formula)
    (by
      intro i m
      obtain ⟨A,a⟩ := h.2.1 i m
      obtain ⟨X,b,u⟩ := t A (h.val a).2
      exact ⟨X,b,A,a,u⟩)
    (fun _ _ _ _ => linked_unique h)
  exact ⟨G,j,fun i X => (k i X).trans
    (and_iff_right_of_imp fun ⟨_,e,_⟩ => (h.val e).1)⟩

def EventSystem (f D S : M) := ∀ A, A ∈ₘ S ↔ Sub A (power ωₘ) ∧ ∃ X, X ∈ₘ D ∧ Image f A X

theorem event_system (f D : M) : ∃ S, EventSystem f D S := by
  obtain ⟨S,t⟩ := separation (power (power ωₘ)) (fun A => ∃ X, X ∈ₘ D ∧ Image f A X)
    (by iu884_formula)
  exact ⟨S,fun A => (t A).trans (and_congr power_spec Iff.rfl)⟩

theorem BinaryChart.image_diff (g : BinaryChart c f) (a : Image f A X)
    (b : IU845.Diff (power ωₘ) A B) (k : ∀ y, y ∈ₘ Y ↔ IU822Internal.binary y ∧ ¬ y ∈ₘ X) :
    Image f B Y := by
  intro y
  rw [k]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨x,e⟩ := g.bij.2.2 _ ((g.carrier _).mpr m)
    exact ⟨x,(b _).mpr ⟨(g.bij.1.val e).1,mt (g.bij.inj.read_image a e).mpr h⟩,e⟩
  · rintro ⟨x,h,e⟩
    exact ⟨(g.carrier _).mp (g.bij.1.val e).2,mt (g.bij.inj.read_image a e).mp ((b _).mp h).2⟩

theorem image_union (h : MapOn F ωₘ S) (j : MapOn G ωₘ D)
    (k : ∀ i X, edge G i X ↔ Linked F f i X)
    (t : ∀ x, x ∈ₘ B ↔ ∃ i A, edge F i A ∧ x ∈ₘ A)
    (u : unionOf G Y) : Image f B Y := by
  intro y
  constructor
  · intro hy
    obtain ⟨i,X,_,e,hx⟩ := (u y).mp hy
    obtain ⟨A,e',a⟩ := (k _ _).mp (app822.mp e)
    obtain ⟨x,m,r⟩ := (a y).mp hx
    exact ⟨x,(t _).mpr ⟨i,A,e',m⟩,r⟩
  · rintro ⟨x,hx,r⟩
    obtain ⟨i,A,e,a⟩ := (t _).mp hx
    have hi := (h.val e).1
    obtain ⟨X,q⟩ := j.2.1 _ hi
    obtain ⟨A',p,v⟩ := (k _ _).mp q
    obtain rfl := h.2.2 _ _ _ e p
    exact (u y).mpr ⟨i,X,nat822.mpr hi,app822.mpr q,(v _).mpr ⟨x,a,r⟩⟩

theorem BinaryChart.sigma (g : BinaryChart c f) (d : borelFamily D) (l : EventSystem f D S) :
    IU845.Sigma ωₘ (power ωₘ) S := by
  refine ⟨fun _ t => ((l _).mp t).1,
    (l _).mpr ⟨sub_self _,c,(d.2 _).mpr (IU822Internal.zf_borel_full (zf822 M) g.carrier),
      g.image_carrier⟩,?_,?_⟩
  · intro A B t b
    obtain ⟨_,X,hx,a⟩ := (l _).mp t
    obtain ⟨Y,hy,e⟩ := d.1.2.2.1 X hx
    exact (l B).mpr ⟨fun _ m => ((b _).mp m).1,Y,hy,g.image_diff a b e⟩
  · intro F B h t
    have p := map845 h
    obtain ⟨G,j,k⟩ := images_sequence p (fun A a => ((l A).mp a).2)
    obtain ⟨Y,m,u⟩ := d.1.2.2.2 G ⟨_,omega822,graph822.mpr j⟩
    refine (l B).mpr ⟨?_,Y,m,image_union p j k t u⟩
    intro x hx
    obtain ⟨_,_,e,a⟩ := (t _).mp hx
    exact ((l _).mp (p.val e).2).1 x a

theorem BinaryChart.borel_image (g : BinaryChart c f)
    (a : IU845.Borel ωₘ (power ωₘ) A) (v : Image f A X) : borel X := by
  obtain ⟨D,d,_⟩ := IU822Internal.zf_borelFamily (zf822 M)
  obtain ⟨S,l⟩ := event_system f D
  have t : A ∈ₘ S := by
    apply a.2 S (g.sigma d l)
    intro n r B hn hr b
    have sub : Sub B (power ωₘ) := fun _ h => ((b _).mp h).1
    obtain ⟨s,e⟩ := g.bij.1.2.1 r hr
    obtain ⟨Y,_,u⟩ := g.bij.inj.image sub
    exact (l B).mpr ⟨sub,Y,(d.2 _).mpr (IU822Internal.zf_borel_cylinder (zf822 M)
      ((g.carrier _).mp (g.bij.1.val e).2) (nat822.mpr hn) (g.cylinder_image e hn b u)),u⟩
  obtain ⟨_,Y,m,h⟩ := (l _).mp t
  exact image_unique h v ▸ (d.2 _).mp m
end InvariantsUniversality.Internal884.Q885.Transfer
