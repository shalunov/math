import IU885Law

/-! Continuity at empty. The complement sequence and its initial unions
belong to M, with the exact same internal time parameter as the input. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {S D c f μ F G A B X Y U x y z v i p : M}

def Comp (c F f i Y : M) :=
  ∃ A X, edge F i A ∧ Image f A X ∧ ∀ r, r ∈ₘ Y ↔ r ∈ₘ c ∧ ¬r ∈ₘ X

theorem BinaryChart.comp_seq (g : BinaryChart c f) (h : MapOn F ωₘ S)
    (ev : ∀ A, A ∈ₘ S ↔ IU845.Borel ωₘ (power ωₘ) A) (d : borelFamily D) :
    ∃ G, MapOn G ωₘ D ∧ ∀ i Y, edge G i Y → Comp c F f i Y := by
  obtain ⟨G,j,k⟩ := graph_of (a:=ωₘ) (b:=D) (Comp c F f) (by iu884_formula)
    (by
      intro i hi
      obtain ⟨A,a⟩ := h.2.1 i hi
      have b := (ev _).mp (h.val a).2
      obtain ⟨X,_,t⟩ := g.bij.inj.image (show Sub A (power ωₘ) from b.1)
      obtain ⟨Y,u,r⟩ := IU822Internal.zf_borel_complement (zf822 M) (g.borel_image b t)
      exact ⟨Y,(d.2 _).mpr u,A,X,a,t,fun y =>
        (r y).trans (and_congr (g.carrier y).symm Iff.rfl)⟩)
    (by
      rintro i _ Y Z ⟨A,X,a,t,r⟩ ⟨B,U,b,k,s⟩
      obtain rfl := h.2.2 _ _ _ a b
      obtain rfl := image_unique t k
      exact ZF.ext (fun y => (r y).trans (s y).symm))
  exact ⟨G,j,fun _ _ e => ((k _ _).mp e).2⟩

theorem BinaryChart.comp_full (g : BinaryChart c f) (h : MapOn F ωₘ S)
    (j : MapOn G ωₘ D) (k : ∀ i Y, edge G i Y → Comp c F f i Y)
    (v : IU845.Vanishes F) : unionOf G c := by
  intro s
  constructor
  · intro a
    obtain ⟨x,e⟩ := g.bij.2.2 _ a
    obtain ⟨i,A,t,m⟩ := v x
    have b := (h.val t).1
    obtain ⟨Y,u⟩ := j.2.1 i b
    obtain ⟨B,X,q,r,l⟩ := k i Y u
    obtain rfl := h.2.2 _ _ _ t q
    exact ⟨i,Y,nat822.mpr b,app822.mpr u,(l _).mpr ⟨a,mt (g.bij.inj.read_image r e).mp m⟩⟩
  · rintro ⟨i,Y,_,e,a⟩
    obtain ⟨_,_,_,_,l⟩ := k i Y (app822.mp e)
    exact ((l _).mp a).1

theorem BinaryChart.comp_grows (g : BinaryChart c f)
    (k : ∀ i Y, edge G i Y → Comp c F f i Y) (l : IU845.Decreasing F)
    (a : initPart G i U) (e : edge G i Y) : Sub U Y := by
  obtain ⟨A,X,t,b,r⟩ := k i Y e
  intro s m
  obtain ⟨j,Z,p,q,w⟩ := (a _).mp m
  obtain ⟨B,V,u,v,d⟩ := k _ _ (app822.mp q)
  obtain ⟨s₀,z⟩ := (d _).mp w
  refine (r _).mpr ⟨s₀,fun h => z ?_⟩
  obtain ⟨x,y⟩ := g.bij.2.2 _ s₀
  exact (g.bij.inj.read_image v y).mpr (l j i B A p u t _ ((g.bij.inj.read_image b y).mp h))

theorem positive_price (a : IU845.Frac ωₘ p)
    (k : ∃ x y, IU845.OP x y p ∧ ¬ IU845.EmptySet x) :
    ∃ r t : Price M, p = code r ∧ t < 1 ∧ 1 ≤ r + t := by
  obtain ⟨r,rfl,l⟩ := frac822 a
  obtain ⟨x,y,o,n⟩ := k
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp o).symm
  have pos : 0 < r := (Q.pos_iff _).mpr (IU822Internal.Budget.Num.pos n)
  obtain ⟨t,_,d,e⟩ := Q.delta l
  have b : t < r+t := by simpa only [zero_add] using (Q.add_lt_add_iff_right t).mpr pos
  exact ⟨r,t,rfl,lt_of_lt_of_le b d,e⟩

theorem Law.continuous (h : Law c f μ) (ad : AD M) :
    IU845.ContinuousAtEmpty ωₘ μ (IU845.Borel ωₘ (power ωₘ)) := by
  intro F u l v p a b
  obtain ⟨r,t,rfl,s,le⟩ := positive_price a b
  obtain ⟨S,ev⟩ := event_set M
  have j : MapOn F ωₘ S := by
    apply map845
    refine ⟨?_,u.2⟩
    intro z hz
    obtain ⟨i,A,e,m,k⟩ := u.1 z hz
    exact ⟨i,A,e,(ev A).mpr m,k⟩
  obtain ⟨D,d,_⟩ := IU822Internal.zf_borelFamily (zf822 M)
  obtain ⟨G,m,k⟩ := h.comp_seq j ev d
  have hc := finite_content (zf822 M)
  have full := hc.wt_below (wt_full (zf822 M) h.carrier)
  obtain ⟨i,U,hi,e,w⟩ := hc.limit (ad822 ad)
    (show sequenceIn G D from ⟨_,omega822,graph822.mpr m⟩)
    (fun _ _ _ q => (d.2 _).mp (m.val (app822.mp q)).2)
    (h.comp_full j m k v) t ((full t).mpr s)
  obtain ⟨Y,y⟩ := m.2.1 _ (nat822.mp hi)
  have by' := w.mono (h.comp_grows k l e y)
  obtain ⟨A,X,j',z,o⟩ := k _ _ y
  have ba := (ev A).mp (j.val j').2
  obtain ⟨q,q1,_⟩ := h.graph.2 A ba
  refine ⟨i,A,q,j',q1,fun hp => ?_⟩
  have bx := (price_read ((h.entry ba z).mp q1) r).mp hp
  have u' : union2 X Y c := by
    intro x
    change x ∈ₘ c ↔ x ∈ₘ X ∨ x ∈ₘ Y
    rw [o]
    exact ⟨fun e' => (Classical.em (x ∈ₘ X)).imp_right fun n => ⟨e',n⟩,
      fun d' => d'.elim (fun e' => (h.carrier _).mpr (h.in_carrier z _ e')) And.left⟩
  have bd : IU845.Disjoint X Y := fun x i' y' => ((o _).mp y').2 i'
  exact (not_lt_of_ge le) ((full _).mp (split_strict ad (h.borel_image ba z)
    ((d.2 _).mp (m.val y).2) u' bd bx by'))
end InvariantsUniversality.Internal884.Q885.Transfer
