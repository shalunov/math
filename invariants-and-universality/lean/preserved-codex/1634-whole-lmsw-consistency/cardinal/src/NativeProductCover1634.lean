import NativeThin1634

/-! Product countable cover for arbitrary actual quotient functions. In
the closed quotient the original function itself is a checked ground set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

variable {V : ZFCModel.{0}} {P Q R : Poset V} {G : Set V.obj} {A B o : V.obj}

theorem product_cover (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (cl : Closed P) (cc : Chain Q V.omega)
    (g : Generic R G) (h : o ∈ G) (sz : V.AtMost A V.omega)
    {f : g.Domain} (m : (carrier e g o).Map f (inc g o A) (inc g o B)) :
    ∃ T, Useful V (DirectedOrder Q) T ∧
      ∀ x y, V.mem x A → V.mem y B →
        (carrier e g o).atPair f (inc g o x) (inc g o y) → V.atPair T x y := by
  obtain ⟨a,rfl⟩ := (readback g).2.1 f
  obtain ⟨p,hp,u⟩ := unique_cone e g h m
  obtain ⟨t,ht,T,z,l⟩ := g.meet_below hp
    (ground_decides e g (thinDP e (DirectedOrder Q) o a A B))
    (fun _ b => thin_below c d e w cl cc sz b.1 fun _ j => u _ (j.trans b))
  refine ⟨T,z,?_⟩
  intro x y hx hy mk
  obtain ⟨s,hs,v⟩ := (seen_mark e g h a _ _).mp mk
  obtain ⟨r,_,i,j⟩ := g.directed _ ht _ hs
  exact l _ _ hx hy ⟨_,i,InName.mono v j⟩

theorem product_one (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (cl : Closed P) (cc : Chain Q V.omega)
    (g : Generic R G) (h : o ∈ G) :
    (carrier e g o).Card (inc g o V.omegaOne) := by
  have k := V.laws.omegaOne_spec
  refine ⟨inc_ordinal e g h _ _ _ _ k.1.1,?_⟩
  intro x hx b
  obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
  obtain ⟨f,m,_,onto⟩ := b
  obtain ⟨T,⟨sz,_⟩,z⟩ := product_cover c d e w cl cc g h (below_one hi) m
  apply smaller k.1 k.2.1
  apply IU16410.ZFCModel.trans _ sz
  obtain ⟨r,j⟩ := V.defineRel V.omegaOne T (fun y t => ∃ a, t = V.ordered a y) (by slots1634)
  apply disjoint_codes j
  · intro y hy
    obtain ⟨x,mx,v⟩ := onto (inc g o y) ((inc_mem e g h _ _).mpr hy)
    obtain ⟨a,ha,rfl⟩ := (inc_members g h _ _).mp mx
    exact ⟨_,z _ _ ha hy (v ▸ (m.2 _ mx).2),a,rfl⟩
  · rintro y z t _ _ _ ⟨a,rfl⟩ ⟨b,u⟩
    exact (ordered_inj (M:=V) u).2

theorem closed_map (c : Coded V P) (cl : Closed P) (g : Generic P G) (h : o ∈ G)
    (sz : V.AtMost A V.omega) {f : g.Domain}
    (m : (carrier c g o).Map f (inc g o A) (inc g o B)) :
    ∃ F, V.Map F A B ∧ inc g o F = f := by
  obtain ⟨T,⟨_,k⟩,z⟩ := product_cover c (unit_code V) c (singleBox P) cl (unit_ccc V) g h sz m
  have one : SingleValued V T := k fun _ _ i j => ⟨_,self i,i,j,trivial⟩
  obtain ⟨F,r⟩ := V.defineRel A B (fun x y => V.atPair T x y) (by slots1634)
  have point (x) (hx : V.mem x A) :
      ∃ y, V.mem y B ∧ (carrier c g o).atPair f (inc g o x) (inc g o y) := by
    obtain ⟨u,j⟩ := m.2 (inc g o x) ((inc_mem c g h _ _).mpr hx)
    obtain ⟨y,hy,v⟩ := (inc_members g h _ _).mp u
    exact ⟨y,hy,v.symm ▸ j⟩
  obtain ⟨fm,t⟩ := r.map (by
    intro x hx
    obtain ⟨y,hy,l⟩ := point x hx
    have a := z _ _ hx hy l
    exact ⟨_,hy,a,fun _ _ b => one _ _ _ b a⟩)
  refine ⟨F,fm,extensional c g _ _ ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := (inc_members g h _ _).mp hv
    obtain ⟨x,hx,rfl⟩ := fm.1 _ ha
    obtain ⟨y,hy,l⟩ := point _ hx
    rw [one _ _ _ (t _ hx) (z _ _ hx hy l),inc_ordered c g h]
    exact l
  · intro hv
    obtain ⟨a,ha,rfl⟩ := m.1 _ hv
    obtain ⟨x,hx,rfl⟩ := (inc_members g h _ _).mp ha
    obtain ⟨y,hy,v⟩ := (inc_members g h _ _).mp (m.2 _ ha).1
    rw [← v] at hv ⊢
    exact (inc_entry c g h _ _ _).mpr ((r.2 _ _ hx hy).mpr (z _ _ hx hy hv))

theorem closed_one (c : Coded V P) (cl : Closed P) (g : Generic P G) (h : o ∈ G) :
    (carrier c g o).Card (inc g o V.omegaOne) :=
  product_one c (unit_code V) c (singleBox P) cl (unit_ccc V) g h

theorem first_one {v : Scale V} {D : Orders v} (a : D.Choices) :
    (carrier D.ground_codes.m₂ a.stage.left V.empty).Card (inc a.stage.left V.empty V.omegaOne) ∧
    (carrier D.ground_codes.m₃ a.stage.full (V.ordered V.empty V.empty)).Card
      (inc a.stage.full (V.ordered V.empty V.empty) V.omegaOne) :=
  ⟨closed_one _ (add_closed _ _) _ ((a.stage.factor _ _).mp a.top₃).1,
    product_one D.ground_codes.m₂ D.ground_codes.last _ (directBox _ _)
      (add_closed _ _) (real_ccc D).1 _ a.top₃⟩

end IU1634.Native
