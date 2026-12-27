import IUActualSurvivalOriginalBlocks

/-!
# Marked recovery in the original relative universe

For the single ground ordinal predicate recovering the data, construct a
bounded ordinal domain, a directed relation, and a marked index. Read the
root in every sufficiently high transitive level by the original decoder.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Inside CutTemplate IUActualGroundForcing
universe u

namespace Inner
attribute [local instance] structureOnX

def incidence (W : World.{u}) (g z : ZFSet.{u}) :=
  ∃ v : Val (Fin 4) W, z = ZFSet.pair (v 0).val (v 1).val ∧
    ZFSet.pair (v 0).val (v 2).val ∈ g ∧ ZFSet.pair (v 1).val (v 3).val ∈ g ∧
    (v 2).val ∈ (v 3).val

theorem DP.incidence :
    DP.{u} (I := Fin 2) (fun W v => incidence W (v 1).val (v 0).val) := by
  have a := DF.var.{u} (I := Fin 2 ⊕ Fin 4)
  have b (i : Fin 4) := a (.inr i)
  exact (((a (.inl 0)).eq ((b 0).pair (b 1))).and
    ((((b 0).pair (b 2)).mem (a (.inl 1))).and
      ((((b 1).pair (b 3)).mem (a (.inl 1))).and ((b 2).mem (b 3))))).exs

namespace World
variable (W : World.{u})

theorem incidence_relation (d g : W.X) :
    ∃ E : W.X, E.val ⊆ d.val.prod d.val ∧
      ∀ i j : W.X, i.val ∈ d.val → j.val ∈ d.val →
        (ZFSet.pair i.val j.val ∈ E.val ↔
          ∃ y z : W.X, ZFSet.pair i.val y.val ∈ g.val ∧
            ZFSet.pair j.val z.val ∈ g.val ∧ y.val ∈ z.val) := by
  obtain ⟨φ,test⟩ := DP.incidence.{u}
  obtain ⟨E,r⟩ := W.separation ⟨_,W.arena.base.prod d.prop d.prop⟩ ![g] φ
  refine ⟨E,fun t ht => ((r ⟨_,W.tr.mem_trans ht E.prop⟩).mp ht).1,?_⟩
  intro i j hi hj
  let p : W.X := ⟨_,W.pair i.prop j.prop⟩
  have read : p.val ∈ E.val ↔ incidence W g.val p.val :=
    (r p).trans ((and_iff_right (ZFSet.pair_mem_prod.mpr ⟨hi,hj⟩)).trans
      (test W (Fin.cons p ![g])))
  refine read.trans ?_
  constructor
  · rintro ⟨v,h,l,u,s⟩
    obtain ⟨e,f⟩ := ZFSet.pair_inj.mp h
    exact ⟨v 2,v 3,e.symm ▸ l,f.symm ▸ u,s⟩
  · rintro ⟨y,z,r⟩
    exact ⟨![i,j,y,z],rfl,r⟩

theorem marked (eq : W.X = W.level W.A W.θ) (pred : W.A ∈ W.X) (x : W.X) :
    ∃ d E i T g : W.X, T.val = Presentation.carrier x.val ∧ Decoded d E i T g x := by
  let T : W.X := ⟨_,W.schemes.carrier_mem x.prop⟩
  obtain ⟨d,F,domain,read⟩ := W.index_collect eq pred T (fun y _ => W.indexed_total eq pred T y)
  have ord : d.val.IsOrdinal := by
    apply ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
    constructor
    · intro i hi j hj
      let v : W.X := ⟨_,W.tr.mem_trans hi d.prop⟩
      let w : W.X := ⟨_,W.tr.mem_trans hj v.prop⟩
      obtain ⟨y,_,a⟩ := (domain v).mp hi
      obtain ⟨z,hz,_,b⟩ := (W.indexed_read eq pred y v a w).mp hj
      exact (domain w).mpr ⟨z,hz,b⟩
    · intro i hi
      let v : W.X := ⟨_,W.tr.mem_trans hi d.prop⟩
      obtain ⟨y,_,a⟩ := (domain v).mp hi
      exact W.indexed_transitive eq pred y v a
  obtain ⟨ψ,test⟩ := (DF.var.{u} (I := Fin 2) 0).mem (DF.var 1)
  obtain ⟨g,hg⟩ := W.separation ⟨_,W.arena.base.prod d.prop T.prop⟩ ![F] ψ
  have sub : g.val ⊆ d.val.prod T.val :=
    fun _ ht => ((hg ⟨_,W.tr.mem_trans ht g.prop⟩).mp ht).1
  have graph (y j : W.X) : ZFSet.pair j.val y.val ∈ g.val ↔
      y.val ∈ T.val ∧ W.indexed T.val y.val j.val := by
    let p : W.X := ⟨_,W.pair j.prop y.prop⟩
    have m : ψ.Realize (Fin.cons p ![F]) ↔ p.val ∈ F.val := test W _
    refine (hg p).trans ?_
    rw [m]
    refine ⟨fun h => (read y j).mp h.2,fun h => ⟨?_,(read y j).mpr h⟩⟩
    exact ZFSet.pair_mem_prod.mpr ⟨(domain j).mpr ⟨y,h⟩,h.1⟩
  have inj (j y z : W.X) (a : ZFSet.pair j.val y.val ∈ g.val)
      (b : ZFSet.pair j.val z.val ∈ g.val) : y = z := by
    obtain ⟨l,r⟩ := (graph y j).mp a
    obtain ⟨h,u⟩ := (graph z j).mp b
    exact W.indexed_inj (D := T) eq pred y z j l h r u
  obtain ⟨i,hx⟩ := W.indexed_total eq pred T x
  obtain ⟨E,es,er⟩ := W.incidence_relation d g
  refine ⟨d,E,i,T,g,rfl,ord,es,Presentation.transitive _,sub,?_,?_,?_,
    (graph x i).mpr ⟨Presentation.root_mem _,hx⟩⟩
  · intro j hj
    obtain ⟨y,h⟩ := (domain j).mp hj
    exact ⟨y,(graph y j).mpr h⟩
  · intro y hy
    obtain ⟨j,hj⟩ := W.indexed_total eq pred T y
    exact ⟨j,(graph y j).mpr ⟨hy,hj⟩⟩
  · intro j k y z a b
    refine ⟨⟨fun e => inj k y z (e ▸ a) b,?_⟩,?_⟩
    · rintro rfl
      exact W.indexed_unique (D := T) eq pred _ j k ((graph _ _).mp a).2 ((graph _ _).mp b).2
    · rw [er j k (ZFSet.pair_mem_prod.mp (sub a)).1 (ZFSet.pair_mem_prod.mp (sub b)).1]
      refine ⟨?_,fun h => ⟨y,z,a,b,h⟩⟩
      rintro ⟨u,v,l,r,h⟩
      rwa [inj j y u a l,inj k z v b r]

end World
end Inner

variable {X Y : ZFSet.{u}} {d r i T g x : X}

theorem marked_wf (tr : X.IsTransitive) (h : Decoded d r i T g x) :
    WellFounded (fun j k : d.val => ZFSet.pair j.val k.val ∈ r.val) := by
  let p (j : d.val) : X := ⟨_,tr.mem_trans j.prop d.prop⟩
  choose f hf using fun j : d.val => h.total (p j) j.prop
  exact Subrelation.wf (fun {j k} e => (h.iso (p j) (p k) (f j) (f k) (hf j) (hf k)).2.mp e)
    (InvImage.wf (Subtype.val ∘ f) ZFSet.mem_wf)

theorem marked_restrict (h : Decoded d r i T g x) (tr : Y.IsTransitive)
    (hd : d.val ∈ Y) (hr : r.val ∈ Y) (hi : i.val ∈ Y) (ht : T.val ∈ Y)
    (hg : g.val ∈ Y) (hx : x.val ∈ Y) (sub : Y ⊆ X) :
    Decoded (W := Y) ⟨_,hd⟩ ⟨_,hr⟩ ⟨_,hi⟩ ⟨_,ht⟩ ⟨_,hg⟩ ⟨_,hx⟩ := by
  let u (w : Y) : X := ⟨w.val,sub w.prop⟩
  refine ⟨h.ordinal,h.relation,h.transitive,h.graph,?_,?_,?_,h.root⟩
  · intro j hj
    obtain ⟨v,hv⟩ := h.total (u j) hj
    exact ⟨⟨_,tr.mem_trans (ZFSet.pair_mem_prod.mp (h.graph hv)).2 ht⟩,hv⟩
  · intro y hy
    obtain ⟨j,hj⟩ := h.onto (u y) hy
    exact ⟨⟨_,tr.mem_trans (ZFSet.pair_mem_prod.mp (h.graph hj)).1 hd⟩,hj⟩
  · intro j k y z a b
    have t := h.iso (u j) (u k) (u y) (u z) a b
    exact ⟨by simpa only [Subtype.ext_iff,u] using t.1,t.2⟩

/-- One marked graph works at all sufficiently high stages. The final
equivalence permits any proposed transitive image and decoding graph. -/
def MarkAt (Y : ZFSet.{u}) (d r i T g x : X) :=
  ∃ (hd : d.val ∈ Y) (hr : r.val ∈ Y) (hi : i.val ∈ Y) (ht : T.val ∈ Y)
    (hg : g.val ∈ Y) (hx : x.val ∈ Y),
    let D : Y := ⟨_,hd⟩
    let E : Y := ⟨_,hr⟩
    let j : Y := ⟨_,hi⟩
    letI := structureOn ∅ Y
    decodeFormula.Realize ![D,E,j,⟨_,ht⟩,⟨_,hg⟩,⟨_,hx⟩] ∧
      ∀ z : Y, (∃ t f : Y, decodeFormula.Realize ![D,E,j,t,f,z]) ↔ z.val = x.val

theorem mark_at (h : Decoded d r i T g x) (tr : Y.IsTransitive)
    (hd : d.val ∈ Y) (hr : r.val ∈ Y) (hi : i.val ∈ Y) (ht : T.val ∈ Y)
    (hg : g.val ∈ Y) (hx : x.val ∈ Y) (sub : Y ⊆ X) : MarkAt Y d r i T g x := by
  let := structureOn ∅ Y
  have a := marked_restrict h tr hd hr hi ht hg hx sub
  have b := (realize_decode tr _ _ _ _ _ _).mpr a
  refine ⟨hd,hr,hi,ht,hg,hx,b,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨t,f,k⟩
    exact congrArg Subtype.val (Decoded.unique tr ((realize_decode tr _ _ _ _ _ _).mp k) a)
  · intro e
    have eq : z = (⟨_,hx⟩ : Y) := Subtype.ext e
    rw [eq]
    exact ⟨_,_,b⟩

variable {θ γ : Ordinal.{u}} {M m s : ZFSet.{u}}

def MarkedIn (p : Seed M θ m) :=
  ∃ d r i T g : levels p.B θ,
    T.val = Presentation.carrier m ∧ d.val.IsOrdinal ∧ d.val.rank < θ ∧
    WellFounded (fun j k : d.val => ZFSet.pair j.val k.val ∈ r.val) ∧
    ∃ a < θ, ∀ b, a ≤ b → b ≤ θ → MarkAt (levels p.B b) d r i T g ⟨m,p.fixed⟩

theorem Seed.markedIn (p : Seed M θ m) (o : Height θ) : MarkedIn p := by
  let W := relativeWorld o p.good
  let v : levels p.B θ := ⟨_,p.fixed⟩
  obtain ⟨d,r,i,t,g,tc,h⟩ := W.marked rfl (predicate_mem o p.small p.sub) v
  obtain ⟨a,ha,hv,b,_⟩ := parameters_below observed p.B o.lim p.good.cuts v ![d,r,i,t,g]
  refine ⟨d,r,i,t,g,tc,h.ordinal,W.rank_lt d h.ordinal,marked_wf W.tr h,a,ha,?_⟩
  intro j l u
  have up := observed.monotone p.B l
  exact mark_at h (observed.transitive _ _) (up (b 0)) (up (b 1)) (up (b 2))
    (up (b 3)) (up (b 4)) (up hv) (observed.monotone p.B u)

theorem Certificate.markedIn (p : Certificate M θ m s) : MarkedIn p.toSeed :=
  p.toSeed.markedIn p.height

/-- Apply the marked presentation to the entire tuple of actual conditions,
order, name, bound and enumeration. The same filter restricts to this very
ordinal code, and evaluation of the original name is unchanged. -/
theorem marked_ground_code (Z : SetUniverse M) (P : InternalForcing M)
    {G : Set P.Conditions} (hg : Generic P G) (ground : Satisfies M)
    {τ : ZFSet.{u}} (ht : τ ∈ M) (hn : HereditaryName P τ) (hγ : γ.toZFSet ∈ M) :
    let θ := (ordinals M).rank
    ∃ d < θ, ∃ e ∈ M, Lists P d e ∧
      ∃ p : Seed M θ (parameters P τ γ d e), MarkedIn p ∧
        ∃ b < θ, γ < b ∧ p.C b.toZFSet ∧
        Presentation.carrier (parameters P τ γ d e) ∈ levels p.B b ∧
        ∃ (cp : P.carrier ∈ levels p.B θ) (co : P.orderCode ∈ levels p.B θ),
          let F := restrict P (observed.transitive p.B θ) cp co
          Generic F G ∧ HereditaryName F τ ∧ val F G τ = val P G τ ∧
          extension F G ⊆ extension P G := by
  let W := Z.world (groundTransitive P)
  have U := W.ground ((sentence_iff W).mp ground)
  obtain ⟨d,hd,e,he,ls,p,v⟩ := old_code P hg Z ground ht hn hγ
  exact ⟨d,hd,e,he,ls,p,p.markedIn U.height,v⟩

end IU.CardinalFoundation.Survival
