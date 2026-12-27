import IU11122NamedOpenHull

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

theorem rectangle_sigma (sig : Sigma V.toSets S c) (sy : Sigma V.toSets y b) :
    ∃ Y δ, IU11121.Product V.toSets S c y b Y δ := by
  obtain ⟨Y,prod⟩ := V.cartesian S y
  let R (s : Nat → V.obj) (u : V.obj) :=
    ∃ l r, V.mem l (s 0) ∧ V.mem r (s 1) ∧ ProdSet V.toSets l r u
  have sub : ∀ u, R (push c (V.env b)) u → V.sub u Y := by
    rintro u ⟨l,r,ml,mr,p⟩ w mw
    obtain ⟨i,j,mi,mj,rfl⟩ := (p _).mp mw
    exact (prod _).mpr ⟨_,_,(V.laws.power_spec _ _).mp (sig.1 _ ml) _ mi,
      (V.laws.power_spec _ _).mp (sy.1 _ mr) _ mj,rfl⟩
  obtain ⟨δ,gen⟩ := generate_class (V := V) (P := R)
    (by intro idx i; unfold R ProdSet; int16410) _ sub
  exact ⟨Y,δ,prod,gen⟩

def QueryRectangle (V : ZFCModel.{0}) (q H f n i w : V.obj) :=
  ∃ z u a, w = V.ordered z u ∧ ActiveTag V q H n z i ∧ V.atPair f i a ∧ V.mem u a

theorem query_rectangle_obs (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (mf : V.Map f V.omega b)
    (prod : IU11121.Product V.toSets S c y b Y δ)
    (n : V.obj) (mi : V.mem i V.omega) : Observed V Y δ (QueryRectangle V q H f n i) := by
  obtain ⟨l,ml,h⟩ := obs_active_tag rc book rq n mi
  obtain ⟨u,rect⟩ := V.cartesian l (V.app f i)
  refine ⟨u,prod.2.2.1 _ ⟨_,_,ml,(mf.2 _ mi).1,rect⟩,?_⟩
  intro w mw
  obtain ⟨z,t,mz,_,rfl⟩ := (prod.1 w).mp mw
  apply (product_entry rect _ _).trans
  rw [h _ mz]
  constructor
  · exact fun a => ⟨_,_,_,rfl,a.1,(mf.2 _ mi).2,a.2⟩
  rintro ⟨z',t',a,eq,act,edge,hit⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact ⟨act,by rw [map_at mf edge]; exact hit⟩

theorem joint_section_event (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (mf : V.Map f V.omega b)
    (prod : IU11121.Product V.toSets S c y b Y δ) (n : V.obj) :
    ∃ e, V.mem e δ ∧ ∀ z u, V.mem z S → V.mem u y →
      (V.atPair e z u ↔ SectionTest V q H f n z u) := by
  let R : GroundRelation V := fun s i w => QueryRectangle V (s 0) (s 1) (s 2) (s 3) i w
  have dr : InternallyCodedRelation V R := by
    intro idx i w
    unfold R QueryRectangle
    repeat' first | apply dActiveTag | apply D.some | apply D.both | apply D.atPair |
      apply D.atom | apply lifteq | apply tOrdered | apply tIndex
  obtain ⟨e,me,read⟩ := obs_some prod.2.1 (enumerate_nat V) dr (push q (push H (push f (V.env n))))
    (fun _ mi => query_rectangle_obs rc book rq mf prod n mi)
  refine ⟨e,me,?_⟩
  intro z u mz mu
  apply (read _ ((prod.1 _).mpr ⟨_,_,mz,mu,rfl⟩)).trans
  constructor
  · rintro ⟨i,mi,z',u',a,eq,act,edge,hit⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ⟨i,mi,act,a,edge,hit⟩
  exact fun ⟨i,mi,act,a,edge,hit⟩ => ⟨i,mi,_,_,a,rfl,act,edge,hit⟩

/-- All joint events are collected in one graph in the original model.
Their parameter sections coincide literally with the factor table. -/
theorem joint_section_graph (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (sy : Sigma V.toSets y b) (mf : V.Map f V.omega b)
    (tb : SectionTable V S b q H f X U) :
    ∃ Y δ D, IU11121.Product V.toSets S c y b Y δ ∧ V.Map D V.omega δ ∧
      ∀ n, V.mem n V.omega → ∀ z u, V.mem z S → V.mem u y →
        (V.atPair (V.app D n) z u ↔ V.mem u (V.app U (V.ordered n z))) := by
  obtain ⟨Y,δ,prod⟩ := rectangle_sigma rc.1 sy
  obtain ⟨r,rel⟩ := V.relate V.omega δ (push q (push H (push f (push S (V.env y)))))
    (fun s => ∀ z u, V.mem z (s 5) → V.mem u (s 6) →
      (V.atPair (s 1) z u ↔ SectionTest V (s 2) (s 3) (s 4) (s 0) z u))
    (by repeat' first | apply dSectionTest | apply D.every | apply D.imp | apply D.iff | apply D.atPair | apply D.atom)
  obtain ⟨D,md,read⟩ := select rel (fun n _ => joint_section_event rc book rq mf prod n)
  exact ⟨Y,δ,D,prod,md,fun n mn z u mz mu => (read n mn z u mz mu).trans
    (tb.2.2 _ mn _ mz u).symm⟩

end
end IU11122
