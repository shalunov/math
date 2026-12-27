import IU885Additive
import IU885BorelImage
import IU845PushFair

/-! A single graph in the original structure, on the actual Borel domain,
whose entries are the unmodified lower cuts on the corresponding events. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {c f μ A B T X Y U x y z v : M}

theorem event_set (M : Type u) [lang.Structure M] [ZF M] :
    ∃ E : M, ∀ A, A ∈ₘ E ↔ IU845.Borel ωₘ (power ωₘ) A := by
  obtain ⟨_,_,_,E,_,_,_,d⟩ := IU845.Join.properties (IU851.Join.host (model M))
    (IU851.Join.sameOmega (model M)) (z:=∅ₘ) zero (C:=power ωₘ) ((model M).power_spec _)
  exact ⟨E,d⟩

structure Law (c f μ : M) : Prop extends BinaryChart c f where
  graph : IU845.Graph μ (IU845.Borel ωₘ (power ωₘ)) (IU845.UnitCut ωₘ)
  entry : ∀ {A X v}, IU845.Borel ωₘ (power ωₘ) A → Image f A X → (edge μ A v ↔ coinValue X v)

theorem law_exists (g : BinaryChart c f) : ∃ μ, Law c f μ := by
  obtain ⟨E,k⟩ := event_set M
  obtain ⟨ν,D,R,d,j,r⟩ := coin_graph (zf822 M)
  have h := graph822.mp j
  have ht (A : M) (a : A ∈ₘ E) : ∃ v, v ∈ₘ R ∧ ∃ X, Image f A X ∧ edge ν X v := by
    have b := (k _).mp a
    obtain ⟨X,_,t⟩ := g.bij.inj.image (show Sub A (power ωₘ) from b.1)
    obtain ⟨v,e⟩ := h.2.1 X ((d.2 X).mpr (g.borel_image b t))
    exact ⟨v,(h.val e).2,X,t,e⟩
  obtain ⟨μ,u,w⟩ := graph_of (a:=E) (b:=R) (fun A v => ∃ X, Image f A X ∧ edge ν X v)
    (by iu884_formula) ht (by
      rintro A _ v t ⟨X,a,m⟩ ⟨Y,b,n⟩
      obtain rfl := image_unique a b
      exact h.2.2 _ _ _ m n)
  have entry {A X v : M} (a : IU845.Borel ωₘ (power ωₘ) A) (b : Image f A X) :
      edge μ A v ↔ coinValue X v := by
    rw [w,←r X v (g.borel_image a b),app822]
    refine ⟨?_,fun e => ⟨(k _).mpr a,X,b,e⟩⟩
    rintro ⟨_,Y,t,e⟩
    obtain rfl := image_unique b t
    exact e
  refine ⟨μ,g,⟨?_,fun A a => (graph845 u).2 A ((k _).mpr a)⟩,@entry⟩
  intro p hp
  obtain ⟨A,v,t,_,e⟩ := u.1 p hp
  have a := (k A).mp t
  obtain ⟨X,_,b⟩ := g.bij.inj.image (show Sub A (power ωₘ) from a.1)
  have m := (entry a b).mp (show edge μ A v from ⟨p,hp,e⟩)
  exact ⟨A,v,a,cut_agree (m.unit (zf822 M) (g.in_carrier b)),e⟩

theorem Law.event (h : Law c f μ) (e : edge μ A v) : IU845.Borel ωₘ (power ωₘ) A := by
  obtain ⟨_,_,b,_,p⟩ := h.graph.1 _ (edge_iff.mp e)
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp p)
  exact b

theorem Law.image (h : Law c f μ) (e : edge μ A v) :
    ∃ X, Image f A X ∧ borel X ∧ coinValue X v := by
  have a := h.event e
  obtain ⟨X,_,b⟩ := h.bij.inj.image (show Sub A (power ωₘ) from a.1)
  exact ⟨X,b,h.borel_image a b,(h.entry a b).mp e⟩

theorem Law.zero_value (h : Law c f μ) (a : IU845.EmptySet A)
    (e : edge μ A v) : IU845.EmptySet v := by
  have t : Image f A ∅ₘ :=
    fun i => iff_of_false (zero i) (fun ⟨x,k,_⟩ => a x k)
  have j := (h.entry (h.event e) t).mp e
  have u : v = ∅ₘ := j.unique (zf822 M) ((finite_content (zf822 M)).zero_value zero)
  exact u.symm ▸ (show IU845.EmptySet (∅ₘ : M) from zero)

theorem Law.additive (h : Law c f μ) (ad : AD M)
    (l : IU845.Disjoint A B) (j : IU845.Union A B T)
    (a : edge μ A x) (b : edge μ B y) (t : edge μ T z) : IU845.CutSum ωₘ x y z := by
  obtain ⟨X,i,hx,v⟩ := h.image a
  obtain ⟨Y,k,hy,w⟩ := h.image b
  obtain ⟨U,m,hu,r⟩ := h.image t
  refine cut_additive ad hx hy ?_ ?_ hu v w r
  · intro s
    change s ∈ₘ U ↔ s ∈ₘ X ∨ s ∈ₘ Y
    rw [m,i,k]
    constructor
    · rintro ⟨p,u,e⟩
      exact ((j _).mp u).elim (fun d => .inl ⟨p,d,e⟩) (fun d => .inr ⟨p,d,e⟩)
    · rintro (⟨p,u,e⟩|⟨p,u,e⟩)
      · exact ⟨p,(j _).mpr (.inl u),e⟩
      · exact ⟨p,(j _).mpr (.inr u),e⟩
  · intro s u q
    obtain ⟨p,hp,e⟩ := (i s).mp u
    exact l p hp ((h.bij.inj.read_image k e).mp q)

theorem Law.full (h : Law c f μ) :
    edge μ (power ωₘ) (IU851.Join.full (model M)) := by
  have b : IU845.Borel ωₘ (power (ωₘ : M)) (power ωₘ) :=
    ⟨sub_self _,fun _ s _ => s.2.1⟩
  obtain ⟨v,e,_⟩ := h.graph.2 _ b
  have t := (h.entry b h.image_carrier).mp e
  have m : v = IU851.Join.full (model M) := by
    apply ZF.ext
    intro p
    refine Iff.trans ?_ (IU851.Join.one845 (model M) p).symm
    refine ⟨fun a => typed_cut (t.unit (zf822 M) (fun _ r => (h.carrier _).mp r)) a,?_⟩
    intro k
    obtain ⟨r,rfl,l⟩ := frac822 k
    exact (price_read t r).mpr (((finite_content (zf822 M)).wt_below
      (wt_full (zf822 M) h.carrier) r).mpr l)
  exact m ▸ (show edge μ (power ωₘ) v from e)
end InvariantsUniversality.Internal884.Q885.Transfer
