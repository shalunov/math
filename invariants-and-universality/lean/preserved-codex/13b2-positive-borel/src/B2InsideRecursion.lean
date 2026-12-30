import B2InsideReplacement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

theorem rowStock.point (o : V.Ordinal a) (d : rowStock V B a G) (ig : I G)
    (m : V.mem i a) (t : V.atPair G i x) : insidePoint V I B i x :=
  ⟨G,ig,fun _ n => d _ (o.1 _ m _ n),(d _ m).2 _ t⟩

theorem rule_reindex (s : relativeHistoryRule V (sharpMarkedDefBase V B) a F x)
    (e : ∀ i, V.mem i a → ∀ y, V.atPair F i y ↔ V.atPair G i y) :
    relativeHistoryRule V (sharpMarkedDefBase V B) a G x := by
  refine ⟨fun _ _ m w t => s.1 _ _ m w ((e _ m _).mpr t),?_⟩
  intro lim z
  exact (s.2 lim z).trans (exists_congr fun i => exists_congr fun y =>
    and_congr_right fun m => and_congr (e i m y) Iff.rfl)

theorem priorStages.stock (h : SharpActualInnerZF V I) (c : priorStages V I B a)
    (o : V.Ordinal a)
    (q : ∀ i z, V.atPair G i z ↔ V.mem i a ∧ I z ∧ insidePoint V I B i z) :
    rowStock V B a G := by
  intro i m
  refine ⟨?_,?_⟩
  · obtain ⟨y,r,t⟩ := c i m
    exact ⟨y,(q _ _).mpr ⟨m,r,t⟩⟩
  intro y t
  obtain ⟨F,f,st,w⟩ := ((q _ _).mp t).2.2
  have oi := ord_mem o m
  apply rule_reindex w
  intro j ji z
  constructor
  · intro jz
    exact (q _ _).mpr ⟨o.1 _ m _ ji,h.right f jz,st.point oi f ji jz⟩
  intro b
  obtain ⟨v,jv⟩ := (st j ji).1
  exact (st.point oi f ji jv).unique (ord_mem oi ji) ((q _ _).mp b).2.2 ▸ jv

theorem insidePoint.limit (h : SharpActualInnerZF V I)
    (ip : I p) (e : stepExpressed V I p B) (o : V.Ordinal a)
    (q : ∀ i z, V.atPair G i z ↔ V.mem i a ∧ I z ∧ insidePoint V I B i z) :
    ∃ y, I y ∧ ∀ u, V.mem u y ↔ ∃ i z, V.mem i a ∧ V.atPair G i z ∧ V.mem u z := by
  obtain ⟨R,r,t⟩ := (insideDef.point h e 1 0).image (s := V.env p)
    h ip (h.ordinals a o) (fun _ => ip)
    (fun _ _ _ m _ _ d b => d.unique (ord_mem o m) b)
  refine ⟨_,h.union R r,?_⟩
  intro u
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨z,zr,v⟩
    obtain ⟨iz,i,m,b⟩ := (t z).mp zr
    exact ⟨_,_,m,(q _ _).mpr ⟨m,iz,b⟩,v⟩
  rintro ⟨i,z,m,b,v⟩
  obtain ⟨_,iz,pz⟩ := (q _ _).mp b
  exact ⟨_,(t _).mpr ⟨iz,i,m,pz⟩,v⟩

end IU13B2.Dyadic.InternalTree.Loom
