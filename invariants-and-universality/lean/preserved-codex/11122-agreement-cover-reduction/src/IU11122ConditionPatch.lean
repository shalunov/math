import IU11122OldDomainName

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

open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable {ord : Forcing.Order V.toSets} (P : Presentation ord)

def SwitchEntry (V : ZFCModel.{0}) (E p a b u q : V.obj) :=
  (V.atPair E q p ∧ IU11121.Extension.Reads V E q u a) ∨
  ((∀ r, V.atPair E r q → ¬ V.atPair E r p) ∧ IU11121.Extension.Reads V E q u b)

theorem switch_name (p a b : V.obj) :
    ∃ w, ∀ u q, V.atPair w u q ↔ SwitchEntry V P.edges p a b u q := by
  obtain ⟨X,hx⟩ := union_set V (childBound V a) (childBound V b)
  obtain ⟨w,rel⟩ := V.relate X P.carrier (push P.edges (push p (push a (V.env b))))
    (fun s => SwitchEntry V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold SwitchEntry IU11121.Extension.Reads; int16410)
  change V.Rel X P.carrier w (SwitchEntry V P.edges p a b) at rel
  refine ⟨w,fun u q => ?_⟩
  constructor
  · intro edge
    obtain ⟨i,j,mi,mj,eq⟩ := rel.1 _ edge
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact (rel.2 _ _ mi mj).mp edge
  intro rule
  have bd : V.mem u X ∧ V.mem q P.carrier := by
    rcases rule with ⟨_,t,qt,e⟩|⟨_,t,qt,e⟩
    · exact ⟨(hx _).mpr (.inl (childBound_has e)),(P.valid _).mpr ((P.edge _ _).mp qt).1⟩
    exact ⟨(hx _).mpr (.inr (childBound_has e)),(P.valid _).mpr ((P.edge _ _).mp qt).1⟩
  exact (rel.2 _ _ bd.1 bd.2).mpr rule

variable {G : Set V.obj} (gen : Generic ord G)

theorem switch_name_read (rule : ∀ u q, V.atPair w u q ↔ SwitchEntry V P.edges p a b u q) :
    (p ∈ G → gen.name w = gen.name a) ∧ (p ∉ G → gen.name w = gen.name b) := by
  have edge {u q t c} (qg : q ∈ G) (qt : V.atPair P.edges q t) (e : V.atPair c u t) :
      gen.mem (gen.name u) (gen.name c) :=
    (gen.members _ _).mpr ⟨u,t,gen.weaker _ qg _ ((P.edge _ _).mp qt),e,rfl⟩
  constructor
  · intro gp
    apply (extension P gen).laws.ext
    intro z
    constructor
    · intro m
      obtain ⟨u,q,qg,h,rfl⟩ := (gen.members _ _).mp m
      rcases (rule _ _).mp h with ⟨_,t,qt,e⟩|⟨bad,_⟩
      · exact edge qg qt e
      obtain ⟨r,_,rq,rp⟩ := gen.directed _ qg _ gp
      exact (bad r ((P.edge _ _).mpr rq) ((P.edge _ _).mpr rp)).elim
    intro m
    obtain ⟨u,t,tg,h,rfl⟩ := (gen.members _ _).mp m
    obtain ⟨q,qg,qt,qp⟩ := gen.directed _ tg _ gp
    exact (gen.members _ _).mpr ⟨u,q,qg,(rule _ _).mpr
      (.inl ⟨(P.edge _ _).mpr qp,t,(P.edge _ _).mpr qt,h⟩),rfl⟩
  intro np
  obtain ⟨D,hd⟩ := V.cut P.carrier (push P.edges (V.env p))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (D.atPair V 1 0 2)
  obtain ⟨s,sg,dec⟩ := gen.ground D
  have avoid := dec.resolve_left (fun hit => np (gen.weaker _ sg _ ((P.edge _ _).mp ((hd _).mp hit).2)))
  apply (extension P gen).laws.ext
  intro z
  constructor
  · intro m
    obtain ⟨u,q,qg,h,rfl⟩ := (gen.members _ _).mp m
    rcases (rule _ _).mp h with ⟨qp,_⟩|⟨_,t,qt,e⟩
    · exact (np (gen.weaker _ qg _ ((P.edge _ _).mp qp))).elim
    exact edge qg qt e
  intro m
  obtain ⟨u,t,tg,h,rfl⟩ := (gen.members _ _).mp m
  obtain ⟨q,qg,qt,qs⟩ := gen.directed _ tg _ sg
  refine (gen.members _ _).mpr ⟨u,q,qg,(rule _ _).mpr (.inr ⟨?_,t,(P.edge _ _).mpr qt,h⟩),rfl⟩
  intro r rq rp
  have rs := ((P.edge _ _).mp rq).trans qs
  exact avoid _ rs ((hd _).mpr ⟨(P.valid _).mpr rs.1,rp⟩)

end
end IU11122
